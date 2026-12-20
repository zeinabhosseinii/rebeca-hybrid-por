package org.rebecalang.rmc;

import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;

import org.rebecalang.compiler.modelcompiler.corerebeca.CoreRebecaLabelUtility;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.*;
import org.rebecalang.rmc.utils.TypesAnalysisUtilities;

/** Admission for the untimed source fragment used with the journal FTTS backend. */
final class JournalFragment {
    private static final Set<String> SCALARS = Set.of("boolean", "byte", "short", "int");
    private static final Set<String> TIMERS = Set.of("now", "currentMessageArrival",
            "currentMessageDeadline", "currentMessageWaitingTime");
    private static final Set<String> BINARY = Set.of(
            "=", "+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">=", "&&", "||");

    private final Set<String> actors;

    private JournalFragment(RebecaModel model) {
        actors = model.getRebecaCode().getReactiveClassDeclaration().stream()
                .map(ReactiveClassDeclaration::getName).collect(Collectors.toUnmodifiableSet());
    }

    static void validate(RebecaModel model) {
        var fragment = new JournalFragment(model);
        var code = model.getRebecaCode();
        require(code.getGlobalVariables().isEmpty() && code.getEnvironmentVariables().isEmpty()
                && code.getFeatureVariables().isEmpty() && code.getRecordDeclaration().isEmpty()
                && code.getInterfaceDeclaration().isEmpty(), "global, environment, feature, record or interface declaration");
        for (var actor : code.getReactiveClassDeclaration()) {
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
            for (var method : actor.getConstructors()) fragment.method(method, Set.of());
            for (var method : actor.getMsgsrvs()) fragment.method(method, Set.of("priority", "globalPriority"));
        }
        for (var instance : code.getMainDeclaration().getMainRebecDefinition()) {
            annotations(instance.getAnnotations(), Set.of("priority"));
            for (var binding : instance.getBindings()) fragment.expression(binding);
            for (var actual : instance.getArguments()) fragment.expression(actual);
        }
    }

    private boolean actorType(Type type) {
        return type != null && !(type instanceof ArrayType) && actors.contains(type.getTypeName());
    }

    private static void annotations(List<Annotation> annotations, Set<String> allowed) {
        require(annotations.size() <= 1, "multiple scheduling annotations");
        for (var annotation : annotations) {
            require(allowed.contains(annotation.getIdentifier()) && annotation.getValue() instanceof Literal,
                    "unsupported scheduling annotation " + annotation.getIdentifier());
        }
    }

    private void method(MethodDeclaration method, Set<String> allowed) {
        annotations(method.getAnnotations(), allowed);
        for (var parameter : method.getFormalParameters()) type(parameter.getType());
        require(method.getBlock() != null, "missing body for " + method.getName());
        statement(method.getBlock());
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
            expression(((OrdinaryVariableInitializer) initializer).getValue());
        }
    }

    private void statement(Statement node) {
        if (node.getClass() == BlockStatement.class) {
            ((BlockStatement) node).getStatements().forEach(this::statement);
        } else if (node.getClass() == FieldDeclaration.class) {
            field((FieldDeclaration) node);
        } else if (node.getClass() == ConditionalStatement.class) {
            var branch = (ConditionalStatement) node;
            expression(branch.getCondition());
            statement(branch.getStatement());
            if (branch.getElseStatement() != null) statement(branch.getElseStatement());
        } else if (node.getClass() == WhileStatement.class) {
            var loop = (WhileStatement) node;
            expression(loop.getCondition());
            statement(loop.getStatement());
        } else if (node instanceof Expression expression) {
            expression(expression);
        } else {
            require(false, "unsupported statement " + node.getClass().getSimpleName());
        }
    }

    private void expression(Expression node) {
        var kind = node.getClass();
        if (kind == Literal.class) {
            type(node.getType());
        } else if (kind == TermPrimary.class) {
            var term = (TermPrimary) node;
            require(!TIMERS.contains(term.getName()), "clock observation " + term.getName());
            term.getIndices().forEach(this::expression);
            if (term.getParentSuffixPrimary() == null) return;
            var suffix = term.getParentSuffixPrimary();
            require(PropertyObservationMetadata.untimed(suffix), "timed message " + term.getName());
            require(CoreRebecaLabelUtility.MSGSRV.equals(term.getLabel())
                    || ("assertion".equals(term.getName()) && suffix.getArguments().size() == 1
                        && CoreRebecaLabelUtility.BUILT_IN_METHOD.equals(term.getLabel())),
                    "unsupported call " + term.getName());
            suffix.getArguments().forEach(this::expression);
        } else if (kind == DotPrimary.class) {
            var member = (DotPrimary) node;
            require(member.getRight().getClass() == TermPrimary.class
                    && CoreRebecaLabelUtility.MSGSRV.equals(((TermPrimary) member.getRight()).getLabel()),
                    "only message sends may use actor member access");
            expression(member.getLeft());
            expression(member.getRight());
        } else if (kind == BinaryExpression.class) {
            var binary = (BinaryExpression) node;
            require(BINARY.contains(binary.getOperator()), "unsupported operator " + binary.getOperator());
            expression(binary.getLeft());
            expression(binary.getRight());
        } else if (kind == UnaryExpression.class) {
            var unary = (UnaryExpression) node;
            require(Set.of("!", "-", "+", "++", "--").contains(unary.getOperator()), "unsupported unary operator");
            expression(unary.getExpression());
        } else if (kind == PlusSubExpression.class) {
            var update = (PlusSubExpression) node;
            var baseType = TypesAnalysisUtilities.expressionValueType(update.getValue());
            require(Set.of("++", "--").contains(update.getOperator())
                    && "int".equals(baseType.getTypeName()), "only int postfix updates");
            expression(update.getValue());
        } else if (kind == CastExpression.class) {
            type(node.getType());
            expression(((CastExpression) node).getExpression());
        } else if (kind == NonDetExpression.class) {
            var choices = ((NonDetExpression) node).getChoices();
            require(!choices.isEmpty() && choices.stream().allMatch(e -> e.getClass() == Literal.class),
                    "choices must have literal alternatives");
            choices.forEach(this::expression);
        } else {
            require(false, "unsupported expression " + kind.getSimpleName());
        }
    }

    private static void require(boolean allowed, String reason) {
        if (!allowed) throw new PropertyObservationMetadata.ConfigurationException(
                "Outside --journal-fragment: " + reason);
    }
}
