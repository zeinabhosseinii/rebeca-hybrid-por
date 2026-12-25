package org.rebecalang.rmc.corerebeca;

import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.BlockStatement;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.ConditionalStatement;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.DotPrimary;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.ForStatement;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.MethodDeclaration;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.NonDetExpression;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.ReactiveClassDeclaration;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.Statement;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.SwitchStatement;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.WhileStatement;
import org.rebecalang.compiler.modelcompiler.probabilisticrebeca.objectmodel.ProbabilisticExpression;
import org.rebecalang.compiler.utils.ExceptionContainer;
import org.rebecalang.rmc.AbstractStatementTranslator;
import org.rebecalang.rmc.FileGeneratorProperties;
import org.rebecalang.rmc.StatementTranslationException;
import org.rebecalang.rmc.StatementTranslatorContainer;
import org.rebecalang.rmc.corerebeca.translator.DotPrimaryExpressionTranslator;
import org.rebecalang.rmc.corerebeca.translator.CoreRebecaNondetExpressionTranslator;
import org.rebecalang.rmc.timedrebeca.TimedRebecaFileGeneratorProperties;
import org.springframework.beans.factory.annotation.Autowired;
import org.springframework.beans.factory.annotation.Qualifier;
import org.springframework.beans.factory.config.ConfigurableBeanFactory;
import org.springframework.context.annotation.Scope;
import org.springframework.stereotype.Component;

@Component
@Scope(ConfigurableBeanFactory.SCOPE_PROTOTYPE)
@Qualifier("CORE_REBECA")
public class CoreRebecaMethodBodyConvertor {
	
	@Autowired
	protected ExceptionContainer exceptionContainer;
	
	private FileGeneratorProperties fileGenerationProperties;
	protected static String TAB = AbstractStatementTranslator.TAB;
	protected static String NEW_LINE = AbstractStatementTranslator.NEW_LINE;
	
	StatementTranslatorContainer statementTranslatorContainer;
	
//	@Autowired
//	public CoreRebecaMethodBodyConvertor(StatementTranslatorContainer statementTranslatorContainer) {
//		this.statementTranslatorContainer = statementTranslatorContainer;
//	}
	
	public void setStatementTranslatorContainer(StatementTranslatorContainer statementTranslatorContainer) {
		this.statementTranslatorContainer = statementTranslatorContainer;
	}
	
	public void initilize(FileGeneratorProperties fileGenerationProperties) {
		this.fileGenerationProperties = fileGenerationProperties;
	}
	
	private String attachInitiativePart(ReactiveClassDeclaration reactiveClassDeclaration, MethodDeclaration methodDeclaration, String retValue) {
		CoreRebecaNondetExpressionTranslator ndExpressionTranslator = 
				((CoreRebecaNondetExpressionTranslator)statementTranslatorContainer.getTranslator(NonDetExpression.class));
		retValue = TAB + TAB + "shift = 1;" + NEW_LINE +
				TAB + TAB + "#ifdef SAFE_MODE" + NEW_LINE + 
				TAB + TAB + TAB + "string reactiveClassName = this->getName();" + NEW_LINE +
				TAB + TAB + TAB + "string methodName = \"" + methodDeclaration.getName() + "\";" + NEW_LINE +
				TAB + TAB +  "#endif" + NEW_LINE +
				ndExpressionTranslator.getNonDetHeadString() + retValue;
		if (fileGenerationProperties.isSafeMode()) {
			String temp = "long arrayIndexChecker = 0;";
			temp += ((DotPrimaryExpressionTranslator)statementTranslatorContainer.getTranslator(DotPrimary.class)).
					getSafeModeBeforeUsageDefinitions();
			retValue = TAB + TAB + temp + NEW_LINE + retValue;
		}
		retValue += ndExpressionTranslator.getNonDetTailString();
		return retValue;
	}
	private static boolean containsLoop(Statement statement) {
		if (statement instanceof ForStatement || statement instanceof WhileStatement)
			return true;
		if (statement instanceof BlockStatement)
			return ((BlockStatement) statement).getStatements().stream()
					.anyMatch(CoreRebecaMethodBodyConvertor::containsLoop);
		if (statement instanceof ConditionalStatement) {
			ConditionalStatement conditional = (ConditionalStatement) statement;
			return containsLoop(conditional.getStatement()) || containsLoop(conditional.getElseStatement());
		}
		if (statement instanceof SwitchStatement)
			return ((SwitchStatement) statement).getSwitchStatementGroups().stream()
					.flatMap(group -> group.getStatements().stream())
					.anyMatch(CoreRebecaMethodBodyConvertor::containsLoop);
		return false;
	}

	public String convertMsgsrvBody(ReactiveClassDeclaration reactiveClassDeclaration, 
			MethodDeclaration methodDeclaration) throws StatementTranslationException {
		statementTranslatorContainer.initialize(fileGenerationProperties);
		// A loop may visit the same syntactic site repeatedly. Use one dynamic
		// path for the entire handler, including choices before and after the loop.
		// The FTTS fault audit also needs to advance the reached prefix on exceptions.
		boolean timedResume = fileGenerationProperties instanceof TimedRebecaFileGeneratorProperties
				&& ((TimedRebecaFileGeneratorProperties) fileGenerationProperties).isTTS();
		if (!timedResume && statementTranslatorContainer.getTranslator(ProbabilisticExpression.class) == null
				&& (fileGenerationProperties.isFttsFaultAudit() || fileGenerationProperties.isJournalFragment() || containsLoop(methodDeclaration.getBlock()))) {
			CoreRebecaNondetExpressionTranslator choiceTranslator =
					(CoreRebecaNondetExpressionTranslator) statementTranslatorContainer.getTranslator(NonDetExpression.class);
			choiceTranslator.useDynamicReplay();
		}
		String retValue = NEW_LINE + statementTranslatorContainer.translate(methodDeclaration.getBlock(), TAB + TAB);
		retValue += TAB + "_RETURN_POINT_" + fileGenerationProperties.getMessageSymbol(methodDeclaration.getName()) + ":" + NEW_LINE;
		retValue = attachInitiativePart(reactiveClassDeclaration, methodDeclaration, retValue);
		retValue += TAB + TAB + "return 0;" + NEW_LINE;
		return retValue;
	}
	
	public String convertSynchMethodBody(ReactiveClassDeclaration reactiveClassDeclaration,
			MethodDeclaration methodDeclaration) throws StatementTranslationException {
		statementTranslatorContainer.initialize(fileGenerationProperties);
		String retValue = NEW_LINE + statementTranslatorContainer.translate(methodDeclaration.getBlock(), TAB + TAB);
		retValue = attachInitiativePart(reactiveClassDeclaration, methodDeclaration, retValue);
		CoreRebecaNondetExpressionTranslator ndExpressionTranslator = 
				((CoreRebecaNondetExpressionTranslator)statementTranslatorContainer.getTranslator(NonDetExpression.class));
		if (ndExpressionTranslator.getNonDetCounter() != 0)
			exceptionContainer.addException(new StatementTranslationException("This version of translator does not support " +
					"nonedeterministic assignment inside synch methods.", 
					methodDeclaration.getLineNumber(), methodDeclaration.getCharacter()));
		return retValue;
	}
	
	public String convertConstructorBody(ReactiveClassDeclaration reactiveClassDeclaration,
			MethodDeclaration methodDeclaration) throws StatementTranslationException {
		statementTranslatorContainer.initialize(fileGenerationProperties);
		String retValue = NEW_LINE + statementTranslatorContainer.translate(methodDeclaration.getBlock(), TAB + TAB);
		retValue = attachInitiativePart(reactiveClassDeclaration, methodDeclaration, retValue);
		CoreRebecaNondetExpressionTranslator ndExpressionTranslator = 
				((CoreRebecaNondetExpressionTranslator)statementTranslatorContainer.getTranslator(NonDetExpression.class));
		if (ndExpressionTranslator.hasNonDetStatement())
			exceptionContainer.addException(new StatementTranslationException("This version of translator does not support " +
					"nonedeterministic assignment inside constructors.", 
					methodDeclaration.getLineNumber(), methodDeclaration.getCharacter()));
		retValue += TAB + TAB + "shift = 0;" + NEW_LINE + TAB + TAB + "return 0;" + NEW_LINE;
		return retValue;
	}
}