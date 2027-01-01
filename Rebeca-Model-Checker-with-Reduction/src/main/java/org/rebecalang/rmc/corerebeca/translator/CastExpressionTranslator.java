package org.rebecalang.rmc.corerebeca.translator;

import org.rebecalang.compiler.modelcompiler.corerebeca.CoreRebecaTypeSystem;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.ArrayType;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.CastExpression;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.Statement;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.Type;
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
public class CastExpressionTranslator extends AbstractStatementTranslator {

	@Autowired
	public CastExpressionTranslator(StatementTranslatorContainer statementTranslatorContainer) {
		super(statementTranslatorContainer);
	}

	public String translate(Statement statement, String tab)
			throws StatementTranslationException {
		CastExpression cExpression = (CastExpression) statement;
		Type source = cExpression.getExpression().getType();
		Type target = cExpression.getType();
		if (target instanceof ArrayType array
				&& statementTranslatorContainer.getFileGenerationProperties().isJournalFragment()) {
			String element = TypesAnalysisUtilities.getCPPTypeName(array.getOrdinaryPrimitiveType());
			return tab + "ariaJournalArrayCast<" + element + ", " + array.getDimensions().get(0) + ">("
					+ statementTranslatorContainer.translate(cExpression.getExpression(), "") + ")";
		}
		if (source == CoreRebecaTypeSystem.FLOAT_TYPE || source == CoreRebecaTypeSystem.DOUBLE_TYPE) {
			if (target == CoreRebecaTypeSystem.INT_TYPE)
				return checkedFloatingCast(cExpression, tab, "Int");
			if (target == CoreRebecaTypeSystem.SHORT_TYPE)
				return checkedFloatingCast(cExpression, tab, "Short");
			if (target == CoreRebecaTypeSystem.BYTE_TYPE)
				return checkedFloatingCast(cExpression, tab, "Byte");
		}
		if (statementTranslatorContainer.getFileGenerationProperties().isJournalFragment()
				&& (target == CoreRebecaTypeSystem.BYTE_TYPE || target == CoreRebecaTypeSystem.SHORT_TYPE)) {
			Type operand = TypesAnalysisUtilities.expressionValueType(cExpression.getExpression());
			if (operand == CoreRebecaTypeSystem.BYTE_TYPE || operand == CoreRebecaTypeSystem.SHORT_TYPE
					|| operand == CoreRebecaTypeSystem.INT_TYPE) {
				return tab + "ariaJournalNarrow<" + TypesAnalysisUtilities.getTypeName(target) + ">("
						+ statementTranslatorContainer.translate(cExpression.getExpression(), "") + ")";
			}
		}
		if (cExpression.getType().canTypeUpCastTo(CoreRebecaTypeSystem.REACTIVE_CLASS_TYPE)) {
			return tab + "(dynamic_cast<" + TypesAnalysisUtilities.getTypeName(cExpression.getType()) + ">("
					+ statementTranslatorContainer.translate(cExpression.getExpression(), "") + "))";
		}
		return tab + "((" + TypesAnalysisUtilities.getTypeName(cExpression.getType()) + ")"
				+ statementTranslatorContainer.translate(cExpression.getExpression(), "") + ")";
	}

	private String checkedFloatingCast(CastExpression expression, String tab, String destination)
			throws StatementTranslationException {
		return tab + "ariaCheckedFloatingTo" + destination + "("
				+ statementTranslatorContainer.translate(expression.getExpression(), "") + ")";
	}
}
