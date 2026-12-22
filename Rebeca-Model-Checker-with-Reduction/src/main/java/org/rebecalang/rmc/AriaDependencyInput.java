package org.rebecalang.rmc;

import com.google.gson.*;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.*;

/** Imports the static SDI relation. Conditional witnesses remain dependent. */
public final class AriaDependencyInput {
    private AriaDependencyInput() {}

    public record Imported(Set<String> conditionalActions, List<Integer> actorOrder,
                           List<List<Integer>> actionPriorities) {}

    public static Imported apply(String path, String sourceHash, Map<String, String> instanceTypes,
                             Map<String, Integer> instanceIndices,
                             Map<String, int[]> modelActions,
                             List<List<List<List<Boolean>>>> matrix) {
        return apply(path, sourceHash, instanceTypes, instanceIndices, modelActions, matrix, false);
    }

    public static Imported apply(String path, String sourceHash, Map<String, String> instanceTypes,
                          Map<String, Integer> instanceIndices, Map<String, int[]> modelActions,
                          List<List<List<List<Boolean>>>> matrix, boolean retainAstDependencies) {
        try {
            JsonObject root = JsonParser.parseString(Files.readString(Path.of(path))).getAsJsonObject();
            int version = root.get("version").getAsInt();
            require(version == 2 || version == 3, "Expected ARIA schema version 2 or 3");
            require(sourceHash != null && root.has("sourceSha256") &&
                    sourceHash.equals(root.get("sourceSha256").getAsString()),
                    "ARIA JSON does not match model source. Regenerate JSON from the same unannotated model.");
            int actorCount = matrix.size();
            int messageCount = matrix.get(0).get(0).get(0).size();
            int[] actorPriorities = new int[actorCount];
            Arrays.fill(actorPriorities, Integer.MAX_VALUE);
            boolean hasActorPriorities = false;
            int actorPriorityCount = 0;
            Set<String> instances = new HashSet<>();
            for (JsonElement element : root.getAsJsonArray("instances")) {
                JsonObject inst = element.getAsJsonObject();
                String name = inst.get("name").getAsString();
                require(instances.add(name), "Duplicate instance " + name);
                require(Objects.equals(instanceTypes.get(name), inst.get("class").getAsString()),
                        "Instance/class mismatch " + name);
                if (inst.has("actorPriority")) {
                    int actor = instanceIndices.getOrDefault(name, -1);
                    int priority = inst.get("actorPriority").getAsInt();
                    require(actor >= 0 && actor < actorCount && priority > 0,
                            "Invalid actor priority for " + name);
                    actorPriorities[actor] = priority;
                    hasActorPriorities = true;
                    actorPriorityCount++;
                }
            }
            require(instances.equals(instanceTypes.keySet()), "Instance inventory mismatch");
            if (version >= 3) require(actorPriorityCount == actorCount,
                    "ARIA v3 instance table must assign every actor priority");
            Map<Integer, int[]> actions = new HashMap<>();
            Set<String> labels = new HashSet<>();
            Map<Integer, String> actionLabels = new HashMap<>();
            List<List<Integer>> actionPriorities = new ArrayList<>();
            for (int i = 0; i < actorCount; i++) {
                List<Integer> row = new ArrayList<>(Collections.nCopies(messageCount, Integer.MAX_VALUE));
                actionPriorities.add(row);
            }
            boolean hasMethodPriorities = false;
            int methodPriorityCount = 0;
            for (JsonElement element : root.getAsJsonArray("actions")) {
                JsonObject action = element.getAsJsonObject();
                int id = action.get("id").getAsInt();
                String label = action.get("instance").getAsString() + "." + action.get("messageServer").getAsString();
                require(modelActions.containsKey(label), "Unknown model action " + label);
                require(labels.add(label) && actions.put(id, modelActions.get(label)) == null,
                        "Duplicate action " + label);
                actionLabels.put(id, label);
                if (action.has("methodPriority")) {
                    int methodPriority = action.get("methodPriority").getAsInt();
                    require(methodPriority > 0, "Method priorities must be positive");
                    int[] slot = modelActions.get(label);
                    require(slot[0] >= 0 && slot[0] < actorCount && slot[1] > 0 && slot[1] < messageCount,
                            "Priority references invalid runtime action " + label);
                    actionPriorities.get(slot[0]).set(slot[1], methodPriority);
                    hasMethodPriorities = true;
                    methodPriorityCount++;
                }
            }
            if (version >= 3) require(methodPriorityCount == labels.size(),
                    "ARIA v3 action table must assign every method priority");
            // Validate the complete table before mutating the caller's matrix.
            Map<String, Boolean> pairs = new HashMap<>();
            int conditional = 0;
            int restoredAstDependencies = 0;
            Set<String> conditionalActions = new HashSet<>();
            for (JsonElement element : root.getAsJsonArray("actionDependencies")) {
                JsonObject pair = element.getAsJsonObject();
                int left = pair.get("left").getAsInt(), right = pair.get("right").getAsInt();
                require(left <= right && actions.containsKey(left) && actions.containsKey(right), "Invalid action pair");
                String cls = pair.get("class").getAsString();
                require(Set.of("ALWAYS", "COND", "INDEPENDENT").contains(cls), "Unknown dependency class " + cls);
                boolean dependent = !cls.equals("INDEPENDENT");
                require(actions.get(left)[0] != actions.get(right)[0] || dependent,
                        "Same-instance actions must retain dependency");
                if (retainAstDependencies && !dependent) {
                    int[] first = actions.get(left), second = actions.get(right);
                    dependent = matrix.get(first[0]).get(first[1]).get(second[0]).get(second[1])
                            || matrix.get(second[0]).get(second[1]).get(first[0]).get(first[1]);
                    if (dependent) restoredAstDependencies++;
                }
                require(pairs.put(left + ":" + right, dependent) == null, "Duplicate pair");
                if (cls.equals("COND")) {
                    conditional++;
                    conditionalActions.add(actionLabels.get(left));
                    conditionalActions.add(actionLabels.get(right));
                }
            }
            long count = actions.size();
            require(pairs.size() == count * (count + 1) / 2, "Incomplete dependency table");
            // Only real model actions participate in the conservative default.
            // Message IDs are local to each actor class: a rectangular matrix also
            // contains slots that cannot name any message server on that instance.
            // The global-ID safety scan must not treat those holes as dependencies.
            for (var row : matrix) for (var actionRow : row) for (var targetRow : actionRow)
                Collections.fill(targetRow, false);
            // A real action omitted from the JSON still remains dependent, even
            // when the exporter marked it unreachable. Only nonexistent slots clear.
            for (int[] left : modelActions.values()) {
                for (int[] right : modelActions.values()) {
                    matrix.get(left[0]).get(left[1]).get(right[0]).set(right[1], true);
                }
            }
            for (var entry : pairs.entrySet()) {
                String[] ids = entry.getKey().split(":");
                int[] left = actions.get(Integer.parseInt(ids[0]));
                int[] right = actions.get(Integer.parseInt(ids[1]));
                matrix.get(left[0]).get(left[1]).get(right[0]).set(right[1], entry.getValue());
                matrix.get(right[0]).get(right[1]).get(left[0]).set(left[1], entry.getValue());
            }
            System.out.println("ARIA-JSON: loaded " + actions.size() + " actions, " + pairs.size()
                    + " pairs; " + conditional + " conditional pairs retained as dependent");
            if (retainAstDependencies) {
                System.out.println("ARIA-JSON: retained " + restoredAstDependencies
                        + " AST dependencies across imported independent pairs");
            }
            List<Integer> actorOrder = null;
            if (hasActorPriorities) {
                List<Integer> ordered = new ArrayList<>();
                for (int i = 0; i < actorCount; i++) ordered.add(i);
                ordered.sort(Comparator.comparingInt((Integer i) -> actorPriorities[i]).thenComparingInt(i -> i));
                actorOrder = List.copyOf(ordered);
            }
            return new Imported(Set.copyOf(conditionalActions), actorOrder,
                    hasMethodPriorities ? List.copyOf(actionPriorities) : null);
        } catch (Exception ex) {
            throw new IllegalArgumentException("Cannot import ARIA JSON " + path + ": " + ex.getMessage(), ex);
        }
    }

    private static void require(boolean condition, String message) {
        if (!condition) throw new IllegalArgumentException(message);
    }
}
