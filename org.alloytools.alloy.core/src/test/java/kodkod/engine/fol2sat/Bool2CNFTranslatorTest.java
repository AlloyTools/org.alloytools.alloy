package kodkod.engine.fol2sat;

import static org.junit.Assert.*;

import java.util.List;

import org.junit.Test;

import kodkod.engine.bool.BooleanConstant;
import kodkod.engine.bool.BooleanFactory;
import kodkod.engine.bool.BooleanFormula;
import kodkod.engine.bool.BooleanValue;
import kodkod.engine.bool.Operator;
import kodkod.engine.config.Options;
import kodkod.engine.satlab.SATFactory;
import kodkod.engine.satlab.SATSolver;

public class Bool2CNFTranslatorTest {

    private BooleanFormula deepCircuit(BooleanFactory factory, int variables) {
        BooleanValue circuit = factory.variable(1);
        for (int i = 2; i <= variables; i++) {
            circuit = i % 2 == 0 ? factory.and(circuit, factory.variable(i))
                    : factory.or(circuit, factory.variable(i));
        }
        return (BooleanFormula) circuit;
    }

    @Test(timeout = 30000)
    public void deepCircuitsTranslateInBothPolarities() {
        for (int variables : new int[] { 20000, 20001 }) {
            BooleanFactory factory = BooleanFactory.factory(variables, new Options());
            checkAllTrue(factory, deepCircuit(factory, variables), variables);
        }
    }

    @Test(timeout = 30000)
    public void deeplyNestedIteConditionsDoNotRecurse() {
        int variables = 20001;
        BooleanFactory factory = BooleanFactory.factory(variables, new Options());
        BooleanValue circuit = factory.variable(1);
        for (int i = 2; i < variables; i += 2) {
            circuit = factory.ite(circuit, factory.variable(i), factory.not(factory.variable(i+1)));
        }
        checkAllTrue(factory, (BooleanFormula) circuit, variables);
    }

    private void checkAllTrue(BooleanFactory factory, BooleanFormula circuit, int variables) {
        for (BooleanFormula root : List.of(circuit, (BooleanFormula) factory.not(circuit))) {
            SATSolver solver = Bool2CNFTranslator.translate(root, variables, SATFactory.DEFAULT);
            try {
                for (int i = 1; i <= variables; i++) solver.addClause(new int[] { i });
                assertEquals(root == circuit, solver.solve());
            } finally {
                solver.free();
            }
        }
    }

    @Test(timeout = 30000)
    public void deepCircuitsSupportIncrementalTranslation() {
        int variables = 20001;
        BooleanFactory factory = BooleanFactory.factory(variables, new Options());
        BooleanFormula circuit = deepCircuit(factory, variables);
        Bool2CNFTranslator translator = Bool2CNFTranslator.translateIncremental(circuit, variables, SATFactory.DEFAULT);
        try {
            assertTrue(translator.solver().solve());
            Bool2CNFTranslator.translateIncremental((BooleanFormula) factory.not(circuit), variables, translator);
            assertFalse(translator.solver().solve());
        } finally {
            translator.solver().free();
        }
    }

    private boolean evaluate(BooleanValue value, int assignment) {
        if (value == BooleanConstant.TRUE) return true;
        if (value == BooleanConstant.FALSE) return false;
        BooleanFormula formula = (BooleanFormula) value;
        Operator operator = formula.op();
        if (operator == Operator.VAR) return (assignment & (1 << (formula.label()-1))) != 0;
        if (operator == Operator.NOT) return !evaluate(formula.input(0), assignment);
        if (operator == Operator.ITE) return evaluate(formula.input(0), assignment)
                ? evaluate(formula.input(1), assignment) : evaluate(formula.input(2), assignment);
        boolean result = operator == Operator.AND;
        for (BooleanFormula input : formula) {
            if (operator == Operator.AND) result &= evaluate(input, assignment);
            else result |= evaluate(input, assignment);
        }
        return result;
    }

    @Test(timeout = 30000)
    public void sharedGatesAndIteConditionsPreserveTruthTables() {
        BooleanFactory factory = BooleanFactory.factory(5, new Options());
        BooleanValue a = factory.variable(1), b = factory.variable(2), c = factory.variable(3);
        BooleanValue d = factory.variable(4), e = factory.variable(5);
        BooleanValue shared = factory.and(a, b);
        BooleanValue conditional = factory.ite(c, factory.or(shared, d), factory.and(factory.not(shared), e));
        List<BooleanValue> roots = List.of(shared, factory.not(shared), conditional, factory.not(conditional),
                factory.and(conditional, factory.or(shared, factory.not(d))),
                factory.ite(shared, conditional, factory.or(factory.not(c), e)));
        for (BooleanValue root : roots) {
            for (int assignment = 0; assignment < 32; assignment++) {
                for (boolean incremental : new boolean[] { false, true }) {
                    SATSolver solver = incremental
                            ? Bool2CNFTranslator.translateIncremental((BooleanFormula) root, 5, SATFactory.DEFAULT).solver()
                            : Bool2CNFTranslator.translate((BooleanFormula) root, 5, SATFactory.DEFAULT);
                    try {
                        for (int i = 1; i <= 5; i++) {
                            solver.addClause(new int[] { (assignment & (1 << (i-1))) != 0 ? i : -i });
                        }
                        assertEquals("assignment " + assignment, evaluate(root, assignment), solver.solve());
                    } finally {
                        solver.free();
                    }
                }
            }
        }
    }
}
