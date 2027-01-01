package org.rebecalang.rmc.corerebeca.translator;

import java.util.List;

import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.ArrayVariableInitializer;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.FieldDeclaration;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.FormalParameterDeclaration;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.OrdinaryVariableInitializer;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.Statement;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.VariableDeclarator;
import org.rebecalang.compiler.modelcompiler.corerebeca.objectmodel.VariableInitializer;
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
public class FieldDeclarationStatementTranslator extends AbstractStatementTranslator {

	protected VariableInitializer initialization;
	
	public void initialize() {
		initialization = null;
	}
	
	@Autowired
	public FieldDeclarationStatementTranslator(StatementTranslatorContainer statementTranslatorContainer) {
		super(statementTranslatorContainer);
	}

	public String translate(Statement statement, String tab)
			throws StatementTranslationException {
		FieldDeclaration fieldDeclaration = (FieldDeclaration) statement;
		var properties = statementTranslatorContainer.getFileGenerationProperties();
		String retValue = "";
		for (VariableDeclarator vd : fieldDeclaration.getVariableDeclarators()) {
			FormalParameterDeclaration formalParameterDeclaration = new FormalParameterDeclaration();
			formalParameterDeclaration.setType(fieldDeclaration.getType());
			formalParameterDeclaration.setName(vd.getVariableName());
			String declaration = resolveFormalParameterDeclarationStatement(formalParameterDeclaration);
			retValue += tab;
			if (vd.getVariableInitializer() != null) {
				String value = resolveVariableInitializer(vd.getVariableInitializer());
				if (properties != null && properties.isJournalFragment()) {
					retValue += journalInitializer(TypesAnalysisUtilities.getCPPTypeName(fieldDeclaration.getType()),
							vd.getVariableName(), value, tab);
				} else {
					retValue += declaration + " = " + value;
				}
			} else {
				retValue += declaration;
				if (properties != null && properties.isJournalFragment())
					retValue += "{}";
			}
			retValue += ";" + NEW_LINE;
		}
		return retValue;
	}

	// A C++ name is already in scope in its own initializer. Rebeca reads
	// the previous binding. Stage a possible capture before declaring the
	// new name. A prefix match is harmless and keeps the expression single-use.
	private static String journalInitializer(String type, String name, String value, String tab) {
		String ref = "_ref_" + name;
		if (!value.contains(ref))
			return type + " " + ref + " = " + value;
		String saved = "ariaInit_" + name;
		return type + " " + saved + " = " + value + ";" + NEW_LINE
				+ tab + type + " " + ref + " = " + saved;
	}

	public String resolveFormalParameterDeclarationStatement(FormalParameterDeclaration formalParameterDeclaration) {
		return TypesAnalysisUtilities.getCPPTypeName(formalParameterDeclaration.getType()) +
			   " _ref_" + formalParameterDeclaration.getName();
	}

	public String resolveVariableInitializer(
			VariableInitializer variableInitializer) throws StatementTranslationException {
		initialization = variableInitializer;
		String retValue = "";
		if (variableInitializer instanceof OrdinaryVariableInitializer) {
			retValue = statementTranslatorContainer.translate(((OrdinaryVariableInitializer) variableInitializer).getValue(), "");
		} else if (variableInitializer instanceof ArrayVariableInitializer) {
			retValue = "{{";
			List<VariableInitializer> values = ((ArrayVariableInitializer) variableInitializer).getValues();
			for (VariableInitializer vi : values)
				retValue += resolveVariableInitializer(vi) + ",";
			retValue += "}}";
		} else {
			throw new StatementTranslationException("Unknown translation rule for initializer type " 
					+ variableInitializer.getClass(), variableInitializer.getLineNumber(), variableInitializer.getCharacter());
		}
		return retValue;
	}

	public Object getInitialization() {
		return initialization;
	}
}