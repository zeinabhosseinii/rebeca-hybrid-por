package org.rebecalang.rmc.corerebeca.translator;

import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.Expression;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.NonDetExpression;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.Statement;
import org.rebecalang.rmc.AbstractStatementTranslator;
import org.rebecalang.rmc.StatementTranslationException;
import org.rebecalang.rmc.StatementTranslatorContainer;
import org.springframework.beans.factory.annotation.Autowired;
import org.springframework.beans.factory.config.ConfigurableBeanFactory;
import org.springframework.context.annotation.Scope;
import org.springframework.stereotype.Component;

@Component("CoreRebecaNondetExpressionTranslator")
@Scope(ConfigurableBeanFactory.SCOPE_PROTOTYPE)
public class CoreRebecaNondetExpressionTranslator extends AbstractStatementTranslator {

	@Autowired
	public CoreRebecaNondetExpressionTranslator(StatementTranslatorContainer statementTranslatorContainer) {
		super(statementTranslatorContainer);
	}

	protected int nonDetCounter;
	private boolean legacyCounterDeclared;
	private boolean dynamicReplay;
	protected String nonDetTailString;
	protected String nonDetHeadString;
	
	public void initialize() {
		nonDetCounter = 0;
		legacyCounterDeclared = false;
		dynamicReplay = false;
		nonDetTailString = "";
		nonDetHeadString = "";
	}
	
	public void useDynamicReplay() {
		dynamicReplay = true;
	}

	public boolean hasNonDetStatement() {
		return !nonDetHeadString.equals("");
	}
	public String getNonDetHeadString() {
		return nonDetHeadString;
	}
	
	public String getNonDetTailString() {
		return nonDetTailString;
	}
	
	public void setNonDetHeadString(String nonDetHeadString) {
		this.nonDetHeadString = nonDetHeadString;
	}
	
	public void setNonDetTailString(String nonDetTailString) {
		this.nonDetTailString = nonDetTailString;
	}

	public String translate(Statement statement, String tab)
			throws StatementTranslationException {
		NonDetExpression ndExpression = (NonDetExpression) statement;
		if (statementTranslatorContainer.getFileGenerationProperties().isTraceGenerator()) {
			String result = nondetResolverForTraceGenerator(ndExpression, getNondetVariableName());
			nonDetCounter++;
			return result;
		}
		return tab + translateIndexedChoice(ndExpression);
	}

	private String translateIndexedChoice(NonDetExpression expression) throws StatementTranslationException {
		int site = nonDetCounter++;
		String cursor = "nonDetIndex" + site;
		String used = "nonDetUsed" + site;
		if (dynamicReplay)
			return translateDynamicChoice(expression, site, cursor);
		int alternatives = expression.getChoices().size();
		nonDetHeadString += TAB + TAB + "static int " + cursor + " = 0;" + NEW_LINE
				+ TAB + TAB + "bool " + used + " = false;" + NEW_LINE;

		// Nested choices advance before their enclosing choice. Each
		// alternative is evaluated in the current dispatch environment.
		String previousTail = nonDetTailString;
		nonDetTailString = "";
		StringBuilder value = new StringBuilder("(").append(used).append(" = true, static_cast<")
				.append(expression.getType().getTypeName()).append(">(");
		appendAlternatives(value, expression, cursor);
		value.append("))");

		nonDetTailString += TAB + TAB + "if (" + used + ") {" + NEW_LINE
				+ TAB + TAB + TAB + "if (++" + cursor + " < " + alternatives + ") return 1;" + NEW_LINE
				+ TAB + TAB + TAB + cursor + " = 0;" + NEW_LINE
				+ TAB + TAB + "}" + NEW_LINE + previousTail;
		return value.toString();
	}

	private String translateDynamicChoice(NonDetExpression expression, int site, String cursor)
			throws StatementTranslationException {
		if (site == 0) {
			nonDetHeadString += TAB + TAB + "static std::vector<ChoiceCursor> choicePath;" + NEW_LINE
					+ TAB + TAB + "ChoiceReplay choiceReplay(choicePath);" + NEW_LINE;
			nonDetTailString += TAB + TAB + "if (choiceReplay.advance()) return 1;" + NEW_LINE;
		}
		nonDetHeadString += TAB + TAB + "size_t " + cursor + ";" + NEW_LINE;
		int alternatives = expression.getChoices().size();
		StringBuilder value = new StringBuilder("(").append(cursor).append(" = choiceReplay.select(")
				.append(alternatives).append("), static_cast<").append(expression.getType().getTypeName())
				.append(">(");
		appendAlternatives(value, expression, cursor);
		return value.append("))").toString();
	}

	private void appendAlternatives(StringBuilder value, NonDetExpression expression, String cursor)
			throws StatementTranslationException {
		int alternatives = expression.getChoices().size();
		for (int index = 0; index < alternatives; index++) {
			if (index + 1 < alternatives)
				value.append(cursor).append(" == ").append(index).append(" ? ");
			value.append('(').append(statementTranslatorContainer.translate(
					expression.getChoices().get(index), "")).append(')');
			if (index + 1 < alternatives) value.append(" : ");
		}
	}

	/** Weighted expressions still use the probability translator's value protocol. */
	public String translateWeightedChoices(NonDetExpression ndExpression, String tab)
			throws StatementTranslationException {
		if (statementTranslatorContainer.getFileGenerationProperties().isTraceGenerator())
			return translate(ndExpression, tab);
		String variable = getNondetVariableName();
		int id = (int) Math.pow(2, nonDetCounter);
		prepareCodeForHeaader(ndExpression, variable);
		prepareCodeForTail(ndExpression, variable);
		nonDetCounter++;
		return "(__tNumber|=" + id + ", " + variable + ")";
	}

	protected String getNondetVariableName() {
		return "nonDetVariable" + nonDetCounter;
	}
	
	protected void prepareCodeForTail(NonDetExpression ndExpression,
			String nonDetVariableName) throws StatementTranslationException {
		
		int nondetId = ((int)Math.pow(2, nonDetCounter));
		String nonDetTailString = "";
		nonDetTailString += TAB + TAB + "if (__tNumber & " + nondetId + ") {" + NEW_LINE +
				TAB + TAB + TAB + 
				"if (false){/*Dummy 'if' statement to create nested else-if easily!*/}" + NEW_LINE;
		
		for (int cnt = 1; cnt < ndExpression.getChoices().size(); cnt++) {
			nonDetTailString += 
					TAB + TAB + TAB + "else if(" + nonDetVariableName + " == " + 
					statementTranslatorContainer.translate(ndExpression.getChoices().get(cnt - 1), "") + ") {" + NEW_LINE +
					TAB + TAB + TAB + TAB + nonDetVariableName + " = " + 
					statementTranslatorContainer.translate(ndExpression.getChoices().get(cnt), "") + ";" + NEW_LINE;
			if (cnt == ndExpression.getChoices().size())
				nonDetTailString += 
					TAB + TAB + TAB + TAB + "__tNumber &= ~" + nondetId + ";" + NEW_LINE;
			nonDetTailString += 
					TAB + TAB + TAB + "}" + NEW_LINE;
		}
		nonDetTailString += 
				TAB + TAB + TAB + "else if(" + nonDetVariableName + " == " + 
					statementTranslatorContainer.translate(ndExpression.getChoices().get(ndExpression.getChoices().size() - 1), "") +
					") {" + NEW_LINE +
				TAB + TAB + TAB + TAB + nonDetVariableName + " = " + 
					statementTranslatorContainer.translate(ndExpression.getChoices().get(0), "") + ";" + NEW_LINE +
				TAB + TAB + TAB + TAB + "__tNumber &= ~" + nondetId + ";" + NEW_LINE +
				TAB + TAB + TAB + "}" + NEW_LINE;

		nonDetTailString += 
				TAB + TAB + TAB + "if (__tNumber & " + nondetId + ") {" + NEW_LINE +
				TAB + TAB + TAB + TAB + "return __tNumber;" + NEW_LINE +
				TAB + TAB + TAB + "}" + NEW_LINE +
				TAB + TAB + "}" + NEW_LINE;
		this.nonDetTailString = nonDetTailString + this.nonDetTailString;
	}

	protected String nondetResolverForTraceGenerator(NonDetExpression ndExpression, String nonDetVariableName) throws StatementTranslationException {
		if (!legacyCounterDeclared) {
			nonDetHeadString += TAB + TAB + "long __tNumber = 0;" + NEW_LINE;
			legacyCounterDeclared = true;
		}
		String retValue = "(__tNumber = randint(" + ndExpression.getChoices().size() + "), ";
		for (int cnt = 0; cnt < ndExpression.getChoices().size() - 1; cnt++) {
			Expression choice = ndExpression.getChoices().get(cnt);
			retValue += "__tNumber == " + cnt + " ? " + statementTranslatorContainer.translate(choice, "") + " : ";
		}
		retValue += statementTranslatorContainer.translate(ndExpression.getChoices().get(ndExpression.getChoices().size() - 1), "") + ")";
		return retValue;		
	}
	
	protected void prepareCodeForHeaader(NonDetExpression ndExpression, String nonDetVariableName) throws StatementTranslationException {
		if (!legacyCounterDeclared) {
			nonDetHeadString += TAB + TAB + "long __tNumber = 0;" + NEW_LINE;
			legacyCounterDeclared = true;
		}
		nonDetHeadString += TAB + TAB + "static " + ndExpression.getType().getTypeName() + 
				" " + nonDetVariableName + " = " + 
				statementTranslatorContainer.translate(ndExpression.getChoices().get(0), "") + ";" + NEW_LINE;
	}

	public int getNonDetCounter() {
		return nonDetCounter;
	}

}
