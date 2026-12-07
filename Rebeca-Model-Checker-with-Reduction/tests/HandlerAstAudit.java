import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import com.google.gson.JsonArray;
import com.google.gson.JsonElement;
import com.google.gson.JsonObject;
import com.google.gson.JsonPrimitive;
import org.rebecalang.compiler.CompilerConfig;
import org.rebecalang.compiler.modelcompiler.RebecaModelCompiler;
import org.rebecalang.compiler.modelcompiler.corerebeca.CoreRebecaLabelUtility;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.*;
import org.rebecalang.compiler.utils.CompilerExtension;
import org.rebecalang.compiler.utils.CoreVersion;
import org.rebecalang.compiler.utils.ExceptionContainer;
import org.springframework.context.annotation.AnnotationConfigApplicationContext;

/** Export a fail-closed subset of the compiler's typed, actor-local handler AST. */
public final class HandlerAstAudit {
    private static final Set<String> SCALARS = Set.of("int", "short", "byte", "boolean");
    private final List<String> fields;
    private final List<String> parameters;

    private HandlerAstAudit(ReactiveClassDeclaration actor, MsgsrvDeclaration handler) {
        fields = new ArrayList<>();
        parameters = new ArrayList<>();
        for (var field : actor.getStatevars()) {
            require(isInt(field.getType()), "store fields must have type int");
            for (var declaration : field.getVariableDeclarators())
                fields.add(declaration.getVariableName());
        }
        for (var parameter : handler.getFormalParameters()) {
            require(isInt(parameter.getType()), "parameters must have type int");
            parameters.add(parameter.getName());
        }
        var names = new HashSet<>(fields);
        require(names.size() == fields.size(), "duplicate field");
        for (String parameter : parameters)
            require(names.add(parameter), "shadowed or duplicate parameter");
    }

    private static void require(boolean valid, String why) {
        if (!valid) throw new IllegalArgumentException(why);
    }

    private static boolean isInt(Type type) {
        return type != null && !(type instanceof ArrayType) && "int".equals(type.getTypeName());
    }

    private static JsonArray node(String name, JsonElement... children) {
        var row = new JsonArray();
        row.add(name);
        for (var child : children) row.add(child);
        return row;
    }

    private static int literalValue(Expression expr) {
        require(expr.getClass() == Literal.class, "expected a scalar literal");
        String text = ((Literal) expr).getLiteralValue();
        if (text.equals("true")) return 1;
        if (text.equals("false")) return 0;
        require(text.matches("-?(0|[1-9][0-9]*)"), "nondecimal literal: " + text);
        return Integer.parseInt(text);
    }

    private int fieldIndex(Expression expression) {
        require(expression.getClass() == TermPrimary.class, "expected a store field");
        var term = (TermPrimary) expression;
        require(term.getIndices().isEmpty() && term.getParentSuffixPrimary() == null &&
            CoreRebecaLabelUtility.STATE_VARIABLE.equals(term.getLabel()), "expected plain local field");
        int index = fields.indexOf(term.getName());
        require(index >= 0, "unknown field: " + term.getName());
        return index;
    }

    private JsonArray expression(Expression e) {
        require(e.getType() != null && !(e.getType() instanceof ArrayType) && SCALARS.contains(e.getType().getTypeName()),
            "non-scalar expression");
        if (e.getClass() == Literal.class)
            return node("literal", new JsonPrimitive(literalValue(e)));
        if (e.getClass() == TermPrimary.class) {
            var term = (TermPrimary) e;
            require(term.getIndices().isEmpty() && term.getParentSuffixPrimary() == null,
                "indexed term or call");
            if (CoreRebecaLabelUtility.STATE_VARIABLE.equals(term.getLabel()))
                return node("field", new JsonPrimitive(fieldIndex(term)));
            int parameter = parameters.indexOf(term.getName());
            require(parameter >= 0, "unknown parameter: " + term.getName());
            return node("parameter", new JsonPrimitive(parameter));
        }
        if (e.getClass() == BinaryExpression.class) {
            var binary = (BinaryExpression) e;
            String name = switch (binary.getOperator()) {
                case "+" -> "add";
                case "==" -> "equal";
                case "<" -> "less";
                default -> throw new IllegalArgumentException("operator " + binary.getOperator());
            };
            return node(name, expression(binary.getLeft()), expression(binary.getRight()));
        }
        if (e.getClass() == NonDetExpression.class) {
            var values = new JsonArray();
            for (var choice : ((NonDetExpression) e).getChoices()) values.add(literalValue(choice));
            require(!values.isEmpty(), "empty choice");
            return node("choice", values);
        }
        throw new IllegalArgumentException("unsupported expression: " + e.getClass().getSimpleName());
    }

    private JsonArray statement(Statement s) {
        if (s == null) return node("skip");
        if (s.getClass() == BlockStatement.class) {
            var children = ((BlockStatement) s).getStatements();
            JsonArray rest = node("skip");
            for (int i = children.size() - 1; i >= 0; i--)
                rest = node("seq", statement(children.get(i)), rest);
            return rest;
        }
        if (s.getClass() == BinaryExpression.class) {
            var assign = (BinaryExpression) s;
            require(assign.getOperator().equals("="), "standalone arithmetic");
            return node("assign", new JsonPrimitive(fieldIndex(assign.getLeft())),
                expression(assign.getRight()));
        }
        if (s.getClass() == ConditionalStatement.class) {
            var conditional = (ConditionalStatement) s;
            return node("branch", expression(conditional.getCondition()),
                statement(conditional.getStatement()), statement(conditional.getElseStatement()));
        }
        if (s.getClass() == TermPrimary.class) {
            var term = (TermPrimary) s;
            require(term.getName().equals("assertion") &&
                CoreRebecaLabelUtility.BUILT_IN_METHOD.equals(term.getLabel()) &&
                term.getParentSuffixPrimary() != null &&
                term.getParentSuffixPrimary().getArguments().size() == 1, "unsupported call");
            return node("assert", expression(term.getParentSuffixPrimary().getArguments().get(0)));
        }
        throw new IllegalArgumentException("unsupported statement: " + s.getClass().getSimpleName());
    }

    private static JsonArray names(List<String> strings) {
        var result = new JsonArray();
        strings.forEach(result::add);
        return result;
    }

    public static void main(String[] args) throws Exception {
        require(args.length == 4, "usage: HandlerAstAudit model.rebeca class handler output.json");
        try (var context = new AnnotationConfigApplicationContext(CompilerConfig.class)) {
            var compiler = context.getBean(RebecaModelCompiler.class);
            var errors = context.getBean(ExceptionContainer.class);
            errors.clear();
            var model = compiler.compileRebecaFile(Path.of(args[0]).toFile(),
                Set.of(CompilerExtension.TIMED_REBECA), CoreVersion.CORE_2_3);
            require(errors.exceptionsIsEmpty(), "typed AST compilation failed");
            var actor = model.getFirst().getRebecaCode().getReactiveClassDeclaration().stream()
                .filter(item -> item.getName().equals(args[1])).findFirst().orElseThrow();
            require(actor.getExtends() == null, "inherited fields are outside this adapter");
            var handler = actor.getMsgsrvs().stream().filter(item -> item.getName().equals(args[2]))
                .findFirst().orElseThrow();
            var adapter = new HandlerAstAudit(actor, handler);
            var result = new JsonObject();
            result.add("fields", names(adapter.fields));
            result.add("parameters", names(adapter.parameters));
            result.add("body", adapter.statement(handler.getBlock()));
            Files.writeString(Path.of(args[3]), result + "\n");
        }
    }
}
