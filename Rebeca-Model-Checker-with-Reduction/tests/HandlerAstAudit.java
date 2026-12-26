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
import org.rebecalang.rmc.utils.TypesAnalysisUtilities;
import org.rebecalang.compiler.modelcompiler.timedrebeca.objectmodel.TimedRebecaParentSuffixPrimary;
import org.rebecalang.compiler.utils.CoreVersion;
import org.rebecalang.compiler.utils.ExceptionContainer;
import org.springframework.context.annotation.AnnotationConfigApplicationContext;

/** Export a fail-closed subset of the compiler's typed, actor-local handler AST. */
public final class HandlerAstAudit {
    private static final Set<String> SCALARS = Set.of("int", "short", "byte", "boolean");
    private final List<String> fields;
    private final List<String> parameters;
    private final boolean journalSyntax;

    private HandlerAstAudit(ReactiveClassDeclaration actor, MsgsrvDeclaration handler, boolean journalSyntax) {
        this.journalSyntax = journalSyntax;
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
        if (e.getClass() == Literal.class) {
            String text = ((Literal) e).getLiteralValue();
            if (journalSyntax && ("true".equals(text) || "false".equals(text)))
                return node("bool", new JsonPrimitive(Boolean.parseBoolean(text)));
            return node("literal", new JsonPrimitive(literalValue(e)));
        }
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
            require(!journalSyntax, "choice syntax is outside the journal scalar batch adapter");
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
            return journalSyntax ? node("block", rest) : rest;
        }
        if (s.getClass() == BinaryExpression.class) {
            var assign = (BinaryExpression) s;
            require(assign.getOperator().equals("="), "standalone arithmetic");
            return node("assign", new JsonPrimitive(fieldIndex(assign.getLeft())),
                expression(assign.getRight()));
        }
        if (s.getClass() == ConditionalStatement.class) {
            var conditional = (ConditionalStatement) s;
            if (journalSyntax && conditional.getElseStatement() == null)
                return node("ifOnly", expression(conditional.getCondition()), statement(conditional.getStatement()));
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

    private static TermPrimary stateTerm(Expression e) {
        require(e.getClass() == TermPrimary.class, "expected field reference");
        var term = (TermPrimary) e;
        require(CoreRebecaLabelUtility.STATE_VARIABLE.equals(term.getLabel()) &&
            term.getParentSuffixPrimary() == null, "expected actor state field");
        return term;
    }

    private static JsonArray sendArgument(Expression e) {
        if (e.getClass() == Literal.class) {
            int value = literalValue(e);
            require(value >= 0 && !"true".equals(((Literal) e).getLiteralValue()) &&
                !"false".equals(((Literal) e).getLiteralValue()), "expected nonnegative integer");
            return node("literal", new JsonPrimitive(value));
        }
        if (e.getClass() == PlusSubExpression.class) {
            var update = (PlusSubExpression) e;
            var term = stateTerm(update.getValue());
            require("++".equals(update.getOperator()) && isInt(term.getType()) &&
                term.getIndices().isEmpty(), "expected int field postfix increment");
            return node("increment", new JsonPrimitive(term.getName()));
        }
        var term = stateTerm(e);
        require(term.getType() instanceof ArrayType array &&
            isInt(array.getOrdinaryPrimitiveType()) &&
            array.getDimensions().size() == 1 && term.getIndices().size() == 1,
            "expected a one-dimensional int array read");
        var offset = term.getIndices().get(0);
        return node("read", new JsonPrimitive(term.getName()),
            new JsonPrimitive(offset.getLineNumber()), sendArgument(offset));
    }

    private static JsonElement timeOffset(Expression expression) {
        if (expression == null) return com.google.gson.JsonNull.INSTANCE;
        boolean negative = expression.getClass() == UnaryExpression.class;
        if (negative) {
            var unary = (UnaryExpression) expression;
            require("-".equals(unary.getOperator()), "expected unary minus for timing");
            expression = unary.getExpression();
        }
        require(expression.getClass() == Literal.class, "expected a decimal timing literal");
        var literal = (Literal) expression;
        require(literal.getLiteralValue().matches("0|[1-9][0-9]*"),
            "expected an unsigned decimal timing magnitude");
        int magnitude = literalValue(literal);
        require(!negative || magnitude != 0, "negative zero is outside timing certificates");
        return new JsonPrimitive(negative ? -magnitude : magnitude);
    }

    private static JsonObject exportSends(ReactiveClassDeclaration actor, MsgsrvDeclaration handler) {
        var result = new JsonObject();
        var bindings = new JsonArray();
        int slot = 0;
        for (var field : actor.getStatevars()) {
            for (var declaration : field.getVariableDeclarators()) {
                var name = new JsonPrimitive(declaration.getVariableName());
                if (isInt(field.getType()))
                    bindings.add(node("intSlot", name, new JsonPrimitive(slot++)));
                else if (field.getType() instanceof ArrayType array &&
                    isInt(array.getOrdinaryPrimitiveType()) && array.getDimensions().size() == 1)
                    bindings.add(node("intArray", name, new JsonPrimitive(array.getDimensions().get(0))));
            }
        }
        var sends = new JsonArray();
        var receiverLines = new JsonArray();
        for (var statement : handler.getBlock().getStatements()) {
            require(statement.getClass() == DotPrimary.class, "expected straight-line self sends");
            var dot = (DotPrimary) statement;
            require(dot.getLeft().getClass() == TermPrimary.class &&
                "self".equals(((TermPrimary) dot.getLeft()).getName()) &&
                dot.getRight().getClass() == TermPrimary.class, "expected self send");
            receiverLines.add(dot.getLeft().getLineNumber());
            var send = (TermPrimary) dot.getRight();
            require(CoreRebecaLabelUtility.MSGSRV.equals(send.getLabel()) &&
                send.getParentSuffixPrimary() != null, "expected message server call");
            var target = actor.getMsgsrvs().stream().filter(m -> m.getName().equals(send.getName()))
                .findFirst().orElseThrow();
            var actual = send.getParentSuffixPrimary().getArguments();
            require(target.getFormalParameters().size() == actual.size() &&
                target.getFormalParameters().stream().allMatch(p -> isInt(p.getType())),
                "expected all-int handler signature");
            var arguments = new JsonArray();
            for (var arg : actual) arguments.add(sendArgument(arg));
            require(send.getParentSuffixPrimary() instanceof TimedRebecaParentSuffixPrimary,
                "expected timed send suffix");
            var suffix = (TimedRebecaParentSuffixPrimary) send.getParentSuffixPrimary();
            sends.add(node("send", new JsonPrimitive(send.getName()), arguments,
                timeOffset(suffix.getAfterExpression()), timeOffset(suffix.getDeadlineExpression())));
        }
        var parameters = new JsonArray();
        for (var parameter : handler.getFormalParameters()) {
            require(isInt(parameter.getType()), "send audit requires int handler parameters");
            parameters.add(node("int", new JsonPrimitive(parameter.getName())));
        }
        result.add("parameters", parameters);
        result.add("bindings", bindings);
        result.add("sends", sends);
        result.add("receiverLines", receiverLines);
        return result;
    }

    /** Export AST facts. Arithmetic and certificate construction run in Lean. */
    private static JsonObject exportLayoutSignature(MsgsrvDeclaration handler) {
        require(handler.getBlock() != null && !handler.isAbstract(), "layout audit requires a concrete handler");
        var types = TypesAnalysisUtilities.getInstance();
        var rows = new JsonArray();
        for (var parameter : handler.getFormalParameters()) {
            var type = parameter.getType();
            var base = TypesAnalysisUtilities.getBaseType(type);
            var shape = new JsonArray();
            if (type instanceof ArrayType array) {
                for (int dimension : array.getDimensions()) {
                    require(dimension > 0, "layout audit requires positive array dimensions");
                    shape.add(dimension);
                }
            }
            String kind = types.isActorReference(type) ? "reference" : base.getTypeName();
            require(Set.of("reference", "boolean", "byte", "short", "int", "float", "double").contains(kind),
                "unsupported payload type: " + kind);
            var field = new JsonObject();
            field.addProperty("name", parameter.getName());
            field.addProperty("kind", kind);
            field.addProperty("base", base.getTypeName());
            field.add("shape", shape);
            rows.add(field);
        }
        var result = new JsonObject();
        result.add("fields", rows);
        return result;
    }

    private static JsonObject exportScalar(ReactiveClassDeclaration actor, MsgsrvDeclaration handler,
            boolean journalSyntax) {
        var adapter = new HandlerAstAudit(actor, handler, journalSyntax);
        var result = new JsonObject();
        result.add("fields", names(adapter.fields));
        result.add("parameters", names(adapter.parameters));
        result.add("body", adapter.statement(handler.getBlock()));
        return result;
    }

    private static JsonArray exportScalarBatch(RebecaModel model) {
        var rows = new JsonArray();
        for (var actor : model.getRebecaCode().getReactiveClassDeclaration()) {
            require(actor.getExtends() == null, "inherited fields are outside this adapter");
            for (var handler : actor.getMsgsrvs()) {
                var row = exportScalar(actor, handler, true);
                row.addProperty("actor", actor.getName());
                row.addProperty("name", handler.getName());
                rows.add(row);
            }
        }
        return rows;
    }

    public static void main(String[] args) throws Exception {
        boolean batch = args.length == 3 && "--scalar-batch".equals(args[2]);
        require(batch || args.length == 4 || (args.length == 5 &&
            Set.of("--sends", "--layout").contains(args[4])),
            "usage: HandlerAstAudit model.rebeca class handler output.json [--sends | --layout], or model.rebeca output.json --scalar-batch");
        try (var context = new AnnotationConfigApplicationContext(CompilerConfig.class)) {
            var compiler = context.getBean(RebecaModelCompiler.class);
            var errors = context.getBean(ExceptionContainer.class);
            errors.clear();
            var model = compiler.compileRebecaFile(Path.of(args[0]).toFile(),
                Set.of(CompilerExtension.TIMED_REBECA), CoreVersion.CORE_2_3);
            require(errors.exceptionsIsEmpty(), "typed AST compilation failed");
            if (batch) {
                Files.writeString(Path.of(args[1]), exportScalarBatch(model.getFirst()) + "\n");
                return;
            }
            var actor = model.getFirst().getRebecaCode().getReactiveClassDeclaration().stream()
                .filter(item -> item.getName().equals(args[1])).findFirst().orElseThrow();
            require(actor.getExtends() == null, "inherited fields are outside this adapter");
            var handler = actor.getMsgsrvs().stream().filter(item -> item.getName().equals(args[2]))
                .findFirst().orElseThrow();
            if (args.length == 5 && "--layout".equals(args[4])) {
                Files.writeString(Path.of(args[3]), exportLayoutSignature(handler) + "\n");
                return;
            }
            if (args.length == 5) {
                Files.writeString(Path.of(args[3]), exportSends(actor, handler) + "\n");
                return;
            }
            Files.writeString(Path.of(args[3]), exportScalar(actor, handler, false) + "\n");
        }
    }
}
