package org.rebecalang.rmc;

import java.util.HashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;

import org.rebecalang.compiler.modelcompiler.abstractrebeca.AbstractTypeSystem;
import org.rebecalang.compiler.modelcompiler.corerebeca.CoreRebecaLabelUtility;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.*;
import org.rebecalang.compiler.utils.CodeCompilationException;
import org.rebecalang.rmc.utils.TypesAnalysisUtilities;

/** Admission for the untimed source fragment used with the journal FTTS backend. */
final class JournalFragment {
    private static final Set<String> SCALARS = Set.of("boolean", "byte", "short", "int");
    private static final Set<String> TIMERS = Set.of("now", "currentMessageArrival",
            "currentMessageDeadline", "currentMessageWaitingTime");
    private static final Set<String> BINARY = Set.of(
            "+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">=", "&&", "||");

    private final Map<String, ReactiveClassDeclaration> actors;

    private JournalFragment(RebecaModel model) {
        actors = model.getRebecaCode().getReactiveClassDeclaration().stream()
                .collect(Collectors.toUnmodifiableMap(ReactiveClassDeclaration::getName, actor -> actor));
    }

    static void validateAndNormalize(RebecaModel model, AbstractTypeSystem types) {
        var fragment = new JournalFragment(model);
        var code = model.getRebecaCode();
        require(code.getGlobalVariables().isEmpty() && code.getEnvironmentVariables().isEmpty()
                && code.getFeatureVariables().isEmpty() && code.getRecordDeclaration().isEmpty()
                && code.getInterfaceDeclaration().isEmpty(), "global, environment, feature, record or interface declaration");
        // Actor names serve as generated filenames and header guards. Use the
        // same restriction on case-sensitive and case-insensitive hosts.
        var generatedActorNames = new HashSet<>(Set.of("abstract", "abstracttimed"));
        for (var actor : code.getReactiveClassDeclaration()) {
            require(generatedActorNames.add(actor.getName().toLowerCase(Locale.ROOT)),
                    "generated actor filename collision " + actor.getName());
            require(actor.getClass() == ReactiveClassDeclaration.class && actor.getExtends() == null
                    && actor.getImplements().isEmpty() && actor.getSynchMethods().isEmpty()
                    && actor.getAnnotations().isEmpty() && !actor.isAbstract(),
                    "unsupported actor declaration " + actor.getName());
            require(actor.getQueueSize() != null && actor.getQueueSize() > 0,
                    "queue capacity must be positive for " + actor.getName());
            for (var field : actor.getStatevars()) fragment.field(field);
            for (var field : actor.getKnownRebecs()) {
                require(fragment.actorType(field.getType()), "expected a known actor type");
                require(field.getVariableDeclarators().stream().allMatch(v -> v.getVariableInitializer() == null),
                        "known actor initializer");
            }
            Type selfType;
            try {
                selfType = types.getType(actor.getName());
            } catch (CodeCompilationException error) {
                throw new PropertyObservationMetadata.ConfigurationException(
                        "Outside --journal-fragment: unresolved self type " + actor.getName());
            }
            for (var method : actor.getConstructors()) fragment.method(method, Set.of(), selfType);
            for (var method : actor.getMsgsrvs())
                fragment.method(method, Set.of("priority", "globalPriority"), selfType);
        }
        for (var instance : code.getMainDeclaration().getMainRebecDefinition()) {
            annotations(instance.getAnnotations(), Set.of("priority"));
            for (var binding : instance.getBindings()) fragment.expression(binding);
            for (var actual : instance.getArguments()) fragment.expression(actual);
        }
    }

    private boolean actorType(Type type) {
        return type != null && !(type instanceof ArrayType) && actors.containsKey(type.getTypeName());
    }

    private static void annotations(List<Annotation> annotations, Set<String> allowed) {
        require(annotations.size() <= 1, "multiple scheduling annotations");
        for (var annotation : annotations) {
            require(allowed.contains(annotation.getIdentifier()) && annotation.getValue() instanceof Literal,
                    "unsupported scheduling annotation " + annotation.getIdentifier());
        }
    }

    private void method(MethodDeclaration method, Set<String> allowed, Type selfType) {
        annotations(method.getAnnotations(), allowed);
        for (var parameter : method.getFormalParameters()) type(parameter.getType());
        require(method.getBlock() != null, "missing body for " + method.getName());
        statement(method.getBlock(), selfType);
    }

    private void type(Type type) {
        require(type != null, "missing type");
        if (type instanceof ArrayType array) {
            require(array.getDimensions().size() == 1 && array.getDimensions().get(0) > 0
                    && SCALARS.contains(array.getOrdinaryPrimitiveType().getTypeName()),
                    "only fixed one-dimensional primitive arrays");
        } else {
            require(SCALARS.contains(type.getTypeName()) || actorType(type),
                    "unsupported type " + type.getTypeName());
        }
    }

    private void field(FieldDeclaration field) {
        type(field.getType());
        for (var variable : field.getVariableDeclarators()) {
            var initializer = variable.getVariableInitializer();
            if (initializer == null) continue;
            require(initializer.getClass() == OrdinaryVariableInitializer.class,
                    "unsupported variable initializer");
            var ordinary = (OrdinaryVariableInitializer) initializer;
            valueOrChoice(ordinary.getValue());
            ordinary.setValue(arrayConversion(field.getType(), ordinary.getValue()));
        }
    }

    private Statement statement(Statement node, Type selfType) {
        if (node.getClass() == BlockStatement.class) {
            ((BlockStatement) node).getStatements().replaceAll(child -> statement(child, selfType));
        } else if (node.getClass() == FieldDeclaration.class) {
            field((FieldDeclaration) node);
        } else if (node.getClass() == ConditionalStatement.class) {
            var branch = (ConditionalStatement) node;
            expression(branch.getCondition());
            branch.setStatement(statement(branch.getStatement(), selfType));
            if (branch.getElseStatement() != null)
                branch.setElseStatement(statement(branch.getElseStatement(), selfType));
        } else if (node.getClass() == WhileStatement.class) {
            var loop = (WhileStatement) node;
            require(countedLoop(loop), "while loop needs an int counter below a literal bound, " +
                    "incremented once at the end of its body");
            expression(loop.getCondition());
            loop.setStatement(statement(loop.getStatement(), selfType));
        } else if (node instanceof Expression expression) {
            effect(expression, selfType);
            if (expression instanceof TermPrimary term && term.getParentSuffixPrimary() != null
                    && CoreRebecaLabelUtility.MSGSRV.equals(term.getLabel()))
                return explicitSelfSend(term, selfType);
        } else {
            require(false, "unsupported statement " + node.getClass().getSimpleName());
        }
        return node;
    }

    /**
     * The guard implies that incrementing the int cannot overflow. The
     * prefix of the body may fault, but cannot change or shadow the counter.
     * Each normal iteration therefore strictly decreases bound - counter.
     */
    private static boolean countedLoop(WhileStatement loop) {
        if (!(loop.getCondition() instanceof BinaryExpression guard)
                || !"<".equals(guard.getOperator())
                || !(guard.getLeft() instanceof TermPrimary counter)
                || !plainInt(counter)
                || !(guard.getRight() instanceof Literal limit)
                || !Set.of("int", "short", "byte").contains(limit.getType().getTypeName())
                || !(loop.getStatement() instanceof BlockStatement block)
                || block.getStatements().isEmpty()) return false;
        try {
            int value = Integer.parseInt(limit.getLiteralValue());
            if (!Integer.toString(value).equals(limit.getLiteralValue())) return false;
        } catch (NumberFormatException ignored) {
            return false;
        }
        var body = block.getStatements();
        int last = body.size() - 1;
        var tail = body.get(last);
        Expression updated;
        if (tail instanceof PlusSubExpression post && "++".equals(post.getOperator())) {
            updated = post.getValue();
        } else if (tail instanceof UnaryExpression pre && "++".equals(pre.getOperator())) {
            updated = pre.getExpression();
        } else {
            return false;
        }
        return updated instanceof TermPrimary term && plainInt(term)
                && counter.getName().equals(term.getName())
                && counter.getLabel().equals(term.getLabel())
                && body.subList(0, last).stream().noneMatch(node -> writesOrShadows(node, counter.getName()));
    }

    private static boolean plainInt(TermPrimary term) {
        return term.getIndices().isEmpty() && term.getParentSuffixPrimary() == null
                && term.getType() != null && "int".equals(term.getType().getTypeName());
    }

    private static boolean writesOrShadows(Statement node, String name) {
        if (node instanceof BlockStatement block)
            return block.getStatements().stream().anyMatch(child -> writesOrShadows(child, name));
        if (node instanceof FieldDeclaration field)
            return field.getVariableDeclarators().stream().anyMatch(v -> name.equals(v.getVariableName()));
        if (node instanceof ConditionalStatement branch)
            return writesOrShadows(branch.getStatement(), name) || writesOrShadows(branch.getElseStatement(), name);
        if (node instanceof WhileStatement loop) return writesOrShadows(loop.getStatement(), name);
        if (node instanceof BinaryExpression assign && "=".equals(assign.getOperator()))
            return namesCounter(assign.getLeft(), name);
        if (node instanceof PlusSubExpression update) return namesCounter(update.getValue(), name);
        if (node instanceof UnaryExpression update && Set.of("++", "--").contains(update.getOperator()))
            return namesCounter(update.getExpression(), name);
        return false;
    }

    private static boolean namesCounter(Expression expression, String name) {
        return expression instanceof TermPrimary term && name.equals(term.getName());
    }

    private static DotPrimary explicitSelfSend(TermPrimary call, Type selfType) {
        var receiver = new TermPrimary();
        receiver.setName("self");
        receiver.setType(selfType);
        receiver.setLabel(CoreRebecaLabelUtility.RESERVED_WORD);
        receiver.setLineNumber(call.getLineNumber());
        receiver.setCharacter(call.getCharacter());

        var send = new DotPrimary();
        send.setLeft(receiver);
        send.setRight(call);
        send.setType(call.getType());
        send.setLineNumber(call.getLineNumber());
        send.setCharacter(call.getCharacter());
        send.getAnnotations().addAll(call.getAnnotations());
        return send;
    }

    // Rebeca permits widening an entire fixed-size numeric array. std::array
    // has no such conversion. Normalize the implicit conversion at its typed
    // boundary so explicit and implicit casts use the same implementation.
    private static Expression arrayConversion(Type target, Expression value) {
        if (!(target instanceof ArrayType to)
                || !(TypesAnalysisUtilities.expressionValueType(value) instanceof ArrayType from)
                || to.getOrdinaryPrimitiveType().getTypeName().equals(from.getOrdinaryPrimitiveType().getTypeName()))
            return value;
        var cast = new CastExpression();
        cast.setType(target);
        cast.setExpression(value);
        cast.setLineNumber(value.getLineNumber());
        cast.setCharacter(value.getCharacter());
        return cast;
    }

    private void effect(Expression node, Type selfType) {
        if (node.getClass() == BinaryExpression.class && "=".equals(((BinaryExpression) node).getOperator())) {
            var assignment = (BinaryExpression) node;
            expression(assignment.getLeft());
            valueOrChoice(assignment.getRight());
            assignment.setRight(arrayConversion(TypesAnalysisUtilities.expressionValueType(
                    assignment.getLeft()), assignment.getRight()));
        } else if (node.getClass() == PlusSubExpression.class) {
            var update = (PlusSubExpression) node;
            validateUpdate(update.getValue(), update.getOperator());
        } else if (node.getClass() == UnaryExpression.class
                && Set.of("++", "--").contains(((UnaryExpression) node).getOperator())) {
            var update = (UnaryExpression) node;
            validateUpdate(update.getExpression(), update.getOperator());
        } else if (node.getClass() == DotPrimary.class) {
            var member = (DotPrimary) node;
            require(member.getRight().getClass() == TermPrimary.class
                    && CoreRebecaLabelUtility.MSGSRV.equals(((TermPrimary) member.getRight()).getLabel()),
                    "only message sends may use actor member access");
            expression(member.getLeft());
            call((TermPrimary) member.getRight(), member.getLeft().getType());
        } else if (node.getClass() == TermPrimary.class
                && ((TermPrimary) node).getParentSuffixPrimary() != null) {
            call((TermPrimary) node, selfType);
        } else {
            expression(node);
        }
    }

    private void validateUpdate(Expression operand, String operator) {
        var type = TypesAnalysisUtilities.expressionValueType(operand);
        require(Set.of("++", "--").contains(operator)
                && type != null && "int".equals(type.getTypeName()), "only int updates");
        expression(operand);
    }

    private void call(TermPrimary term, Type receiver) {
        var suffix = term.getParentSuffixPrimary();
        require(suffix != null && PropertyObservationMetadata.untimed(suffix), "timed message " + term.getName());
        require(CoreRebecaLabelUtility.MSGSRV.equals(term.getLabel())
                || ("assertion".equals(term.getName()) && suffix.getArguments().size() == 1
                    && CoreRebecaLabelUtility.BUILT_IN_METHOD.equals(term.getLabel())),
                "unsupported call " + term.getName());
        require(term.getIndices().isEmpty(), "indexed call");
        var args = suffix.getArguments();
        args.forEach(this::expression);
        if (args.stream().noneMatch(a -> TypesAnalysisUtilities.expressionValueType(a) instanceof ArrayType))
            return;
        var actor = actors.get(receiver.getTypeName());
        require(actor != null, "unresolved array send receiver");
        var target = actor.getMsgsrvs().stream().filter(m -> m.getName().equals(term.getName()))
                .findFirst().orElse(null);
        require(target != null && target.getFormalParameters().size() == args.size(),
                "unresolved array send signature");
        for (int i = 0; i < args.size(); i++)
            args.set(i, arrayConversion(target.getFormalParameters().get(i).getType(), args.get(i)));
    }

    private void valueOrChoice(Expression node) {
        if (node.getClass() == NonDetExpression.class) {
            var choices = ((NonDetExpression) node).getChoices();
            require(!choices.isEmpty() && choices.stream().allMatch(e -> e.getClass() == Literal.class),
                    "choices must have literal alternatives");
            choices.forEach(this::expression);
        } else {
            expression(node);
        }
    }

    // Value operands have no writes, sends, or choice-cursor updates.
    private void expression(Expression node) {
        var kind = node.getClass();
        if (kind == Literal.class) {
            type(node.getType());
        } else if (kind == TermPrimary.class) {
            var term = (TermPrimary) node;
            require(!TIMERS.contains(term.getName()), "clock observation " + term.getName());
            term.getIndices().forEach(this::expression);
            require(term.getParentSuffixPrimary() == null, "call inside a value expression");
        } else if (kind == BinaryExpression.class) {
            var binary = (BinaryExpression) node;
            require(BINARY.contains(binary.getOperator()), "unsupported operator " + binary.getOperator());
            expression(binary.getLeft());
            expression(binary.getRight());
        } else if (kind == UnaryExpression.class) {
            var unary = (UnaryExpression) node;
            require(Set.of("!", "-", "+").contains(unary.getOperator()),
                    "unsupported unary operator in a value expression " + unary.getOperator());
            expression(unary.getExpression());
        } else if (kind == CastExpression.class) {
            type(node.getType());
            expression(((CastExpression) node).getExpression());
        } else {
            require(false, "unsupported value expression " + kind.getSimpleName());
        }
    }

    private static void require(boolean allowed, String reason) {
        if (!allowed) throw new PropertyObservationMetadata.ConfigurationException(
                "Outside --journal-fragment: " + reason);
    }
}
