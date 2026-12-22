package org.rebecalang.rmc.corerebeca.translator;

import java.util.Set;

import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.BinaryExpression;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.Expression;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.Literal;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.TermPrimary;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.Statement;
import org.rebecalang.compiler.modelcompiler.corerebeca.CoreRebecaTypeSystem;
import org.rebecalang.rmc.AbstractStatementTranslator;
import org.rebecalang.rmc.StatementTranslationException;
import org.rebecalang.rmc.StatementTranslatorContainer;
import org.rebecalang.rmc.utils.TypesAnalysisUtilities;
import org.springframework.beans.factory.annotation.Autowired;
import org.springframework.beans.factory.config.ConfigurableBeanFactory;
import org.springframework.context.annotation.Scope;
import org.springframework.stereotype.Component;

@Component
@Scope(ConfigurableBeanFactory.SCOPE_PROTOTYPE)
public class BinaryExpressionTranslator extends AbstractStatementTranslator {

	private static final Set<String> COMPARISONS = Set.of("==", "!=", "<", "<=", ">", ">=");

	@Autowired
	public BinaryExpressionTranslator(StatementTranslatorContainer statementTranslatorContainer) {
		super(statementTranslatorContainer);
	}

	@Override
	public String translate(Statement statement, String tab)
			throws StatementTranslationException {
		BinaryExpression bExpression = (BinaryExpression) statement;
		String left = statementTranslatorContainer.translate(bExpression.getLeft(), "");
		String right = statementTranslatorContainer.translate(bExpression.getRight(), "");
		String operator = bExpression.getOperator();
		boolean compound = operator.length() > 1 && operator.endsWith("=");
		String operation = checkedOperation(compound ? operator.substring(0, operator.length() - 1) : operator);
		if (operation != null && isIntegral(bExpression.getLeft()) && isIntegral(bExpression.getRight())) {
			// Braced operands evaluate in source order under C++11.
			if (compound && TypesAnalysisUtilities.expressionValueType(bExpression.getLeft()) == CoreRebecaTypeSystem.INT_TYPE)
				return tab + "ariaUpdateInt({ariaIntTarget(" + left + "), " + right + "}, AriaIntOp::" + operation + ")";
			if (!compound) {
				if ("+".equals(operator))
					return tab + "ariaCheckedIntAdd({" + left + ", " + right + "})";
				return tab + "ariaCheckedInt({" + left + ", " + right + "}, AriaIntOp::" + operation + ")";
			}
		}
		if (statementTranslatorContainer.getFileGenerationProperties().isJournalFragment()) {
			if ("=".equals(operator) && requiresEvaluation(bExpression.getLeft())) {
				// Bind the destination before evaluating the value. In particular,
				// an invalid index wins over a fault on the right-hand side.
				return tab + "([&]() { auto&& __aria_target = " + left
						+ "; __aria_target = " + right + "; }())";
			}
			if (COMPARISONS.contains(operator)
					&& requiresEvaluation(bExpression.getLeft()) && requiresEvaluation(bExpression.getRight())) {
				return tab + "([&]() { auto __aria_left = " + left + "; auto __aria_right = "
						+ right + "; return __aria_left " + operator + " __aria_right; }())";
			}
		}
		return tab + "(" + left + operator + right + ")";
	}

	// Only bare field/parameter reads and literals have no runtime checks in value position.
	private static boolean requiresEvaluation(Expression operand) {
		return !(operand instanceof Literal)
				&& (!(operand instanceof TermPrimary term) || !term.getIndices().isEmpty());
	}

	private static boolean isIntegral(Expression operand) {
		var type = TypesAnalysisUtilities.expressionValueType(operand);
		return type != null && type.canTypeUpCastTo(CoreRebecaTypeSystem.INT_TYPE);
	}

	private static String checkedOperation(String operator) {
		switch (operator) {
		case "+": return "add";
		case "-": return "subtract";
		case "*": return "multiply";
		case "/": return "divide";
		case "%": return "remainder";
		case "<<": return "leftShift";
		case ">>": return "rightShift";
		default: return null;
		}
	}
}
