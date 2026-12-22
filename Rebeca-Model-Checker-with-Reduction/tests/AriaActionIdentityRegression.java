import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Set;

import org.rebecalang.compiler.CompilerConfig;
import org.rebecalang.compiler.modelcompiler.RebecaModelCompiler;
import org.rebecalang.compiler.utils.CompilerExtension;
import org.rebecalang.compiler.utils.CoreVersion;
import org.rebecalang.compiler.utils.ExceptionContainer;
import org.rebecalang.rmc.ERDGSafetyAnalyzer;
import org.springframework.context.annotation.AnnotationConfigApplicationContext;

/** Checks that a high local message ID cannot certify another actor's handler. */
public final class AriaActionIdentityRegression {
    public static void main(String[] args) throws Exception {
        Path source = Files.createTempFile("JournalActionIdentity", ".rebeca");
        try (var context = new AnnotationConfigApplicationContext(CompilerConfig.class)) {
            var modelSource = new StringBuilder("reactiveclass First(2) { First() {}\n");
            for (int id = 1; id <= 1001; id++) {
                modelSource.append("msgsrv work").append(id).append("() {}\n");
            }
            modelSource.append("""
                }
                reactiveclass Second(2) {
                    Second() { self.check(); }
                    msgsrv check() { assertion(false); }
                }
                main { First first():(); Second second():(); }
                """);
            Files.writeString(source, modelSource);
            var compiler = context.getBean(RebecaModelCompiler.class);
            var result = compiler.compileRebecaFile(source.toFile(),
                    Set.of(CompilerExtension.TIMED_REBECA), CoreVersion.CORE_2_3);
            if (!context.getBean(ExceptionContainer.class).exceptionsIsEmpty()) {
                throw new AssertionError("Could not compile high-message-ID model");
            }
            var metadata = ERDGSafetyAnalyzer.passiveSendActions(result.getFirst());
            if (!metadata.passive.get(0).get(1001)) {
                throw new AssertionError("Expected first.work1001 to be passive");
            }
            if (metadata.passive.get(1).get(1) || metadata.safe.get(1).get(1)) {
                throw new AssertionError("first.work1001 must not certify second.check");
            }
            System.out.println("PASS: actor 0 message 1001 cannot certify actor 1 message 1");
        } finally {
            Files.deleteIfExists(source);
        }
    }
}
