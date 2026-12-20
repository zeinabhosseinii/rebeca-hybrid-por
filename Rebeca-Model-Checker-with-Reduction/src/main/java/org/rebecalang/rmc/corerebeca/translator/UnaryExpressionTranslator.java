package org.rebecalang.rmc.corerebeca.translator;

import org.rebecalang.compiler.modelcompiler.corerebeca.CoreRebecaTypeSystem;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.Literal;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.Statement;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.UnaryExpression;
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
public class UnaryExpressionTranslator extends AbstractStatementTranslator {

	@Autowired
	public UnaryExpressionTranslator(StatementTranslatorContainer statementTranslatorContainer) {
		super(statementTranslatorContainer);
	}

	public String translate(Statement statement, String tab)
			throws StatementTranslationException {
		UnaryExpression uExpression = (UnaryExpression) statement;
		String operand = statementTranslatorContainer.translate(uExpression.getExpression(), "");
		String operator = uExpression.getOperator();
		if ("-".equals(operator) && uExpression.getExpression() instanceof Literal
				&& "2147483648".equals(operand))
			return tab + "(-2147483647 - 1)";
		if (TypesAnalysisUtilities.expressionValueType(uExpression.getExpression()) == CoreRebecaTypeSystem.INT_TYPE) {
			switch (operator) {
			case "-": return tab + "ariaCheckedInt({0, " + operand + "}, AriaIntOp::subtract)";
			case "++": return tab + "ariaUpdateInt({ariaIntTarget(" + operand + "), 1}, AriaIntOp::add)";
			case "--": return tab + "ariaUpdateInt({ariaIntTarget(" + operand + "), 1}, AriaIntOp::subtract)";
			}
		}
		return tab + "(" + operator + operand + ")";
	}

}
