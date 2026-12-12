package org.alloytools.alloy.core;

import java.nio.file.Files;
import java.lang.reflect.InvocationTargetException;
import java.util.HashMap;
import java.util.List;
import edu.mit.csail.sdg.alloy4.A4Reporter;
import edu.mit.csail.sdg.alloy4.Err;
import edu.mit.csail.sdg.parser.CompModule;
import edu.mit.csail.sdg.parser.CompUtil;
import edu.mit.csail.sdg.translator.A4Options;
import edu.mit.csail.sdg.translator.TranslateAlloyToKodkod;
import kodkod.ast.Expression;
import kodkod.ast.Formula;
import kodkod.ast.IntConstant;
import kodkod.ast.Relation;
import kodkod.engine.Evaluator;
import kodkod.engine.config.AbstractReporter;
import kodkod.engine.ltl2fol.InvalidMutableExpressionException;
import kodkod.engine.satlab.SATFactory;
import kodkod.instance.Instance;
import kodkod.instance.PardinusBounds;
import kodkod.instance.TupleSet;
import kodkod.instance.Universe;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;
import static org.junit.Assert.*;

/** Regression tests for symbolic-bound evaluation and field-name resolution. */
public class AlloyPerformanceRegressionTest {
    @Rule public TemporaryFolder files = new TemporaryFolder();

    private static void bounds(PardinusBounds b, Relation r, TupleSet lower, TupleSet upper) {
        assertEquals(r + " lower", lower, b.lowerBound(r));
        assertEquals(r + " upper", upper, b.upperBound(r));
    }

    @Test public void productsComplementsDependenciesAndClonesKeepTheirBounds() {
        Universe u = new Universe(List.of("a", "b", "c", "unused"));
        var f = u.factory();
        PardinusBounds b = new PardinusBounds(u);
        Relation x = Relation.unary_variable("x"), y = Relation.unary("y");
        b.bound(x, f.setOf("a"), f.setOf("a", "b"));
        b.bound(y, f.setOf("b"), f.setOf("b", "c"));
        for (int i = 0; i < 30; i++) b.bound(Relation.unary("unrelated" + i), f.allOf(1));
        Relation product = Relation.binary("product"), difference = Relation.unary("difference");
        Relation intersection = Relation.unary("intersection"), chain = Relation.unary("chain");
        b.boundExactly(product, x.product(y));
        b.boundExactly(difference, x.difference(y));
        b.boundExactly(intersection, x.intersection(y));
        b.boundExactly(chain, difference.union(b.reify(f.setOf("c"))));
        PardinusBounds copy = b.clone();
        b.resolve(new AbstractReporter() {});
        bounds(b, product, f.setOf(f.tuple("a", "b")), f.setOf("a", "b").product(f.setOf("b", "c")));
        bounds(b, difference, f.setOf("a"), f.setOf("a"));
        bounds(b, intersection, f.noneOf(1), f.setOf("b"));
        bounds(b, chain, f.setOf("a", "c"), f.setOf("a", "c"));
        // A different resolution must observe the clone's current concrete bounds.
        copy.bound(x, f.noneOf(1), f.setOf("c"));
        copy.resolve(new AbstractReporter() {});
        bounds(copy, difference, f.noneOf(1), f.setOf("c"));
        bounds(copy, product, f.noneOf(2), f.setOf("c").product(f.setOf("b", "c")));
        bounds(b, difference, f.setOf("a"), f.setOf("a"));
    }

    @Test public void constantsRetainTheWholeUniverseAndIntegerBounds() {
        Universe u = new Universe(List.of("a", "unused", "-2", "-1", "0", "1"));
        var f = u.factory();
        PardinusBounds b = new PardinusBounds(u);
        for (int i = -2; i <= 1; i++) b.boundExactly(i, f.setOf(Integer.toString(i)));
        Relation all = Relation.unary("all"), ints = Relation.unary("ints"), one = Relation.unary("one");
        Relation identity = Relation.binary("identity"), atom = Relation.unary("atom");
        b.boundExactly(all, Expression.UNIV);
        b.boundExactly(ints, Expression.INTS);
        b.boundExactly(one, IntConstant.constant(1).toExpression());
        b.boundExactly(identity, Expression.IDEN);
        b.boundExactly(atom, b.reify(f.setOf("a")));
        b.resolve(new AbstractReporter() {});
        TupleSet id = f.noneOf(2);
        for (Object value : u) id.add(f.tuple(value, value));
        bounds(b, all, f.allOf(1), f.allOf(1));
        bounds(b, ints, f.setOf("-2", "-1", "0", "1"), f.setOf("-2", "-1", "0", "1"));
        bounds(b, one, f.setOf("1"), f.setOf("1"));
        bounds(b, identity, id, id);
        bounds(b, atom, f.setOf("a"), f.setOf("a"));
    }

    @Test public void closureAndPrimedBoundsKeepTheirMeanings() {
        Universe u = new Universe(List.of("a", "b", "c"));
        var f = u.factory();
        PardinusBounds b = new PardinusBounds(u);
        Relation edge = Relation.binary_variable("edge"), closure = Relation.binary("closure");
        Relation next = Relation.binary_variable("next");
        TupleSet low = f.setOf(f.tuple("a", "b"));
        TupleSet high = f.setOf(f.tuple("a", "b"), f.tuple("b", "c"));
        b.bound(edge, low, high);
        b.boundExactly(closure, edge.closure());
        b.boundExactly(next, edge.prime());
        b.resolve(new AbstractReporter() {});
        TupleSet transitive = high.clone(); transitive.add(f.tuple("a", "c"));
        bounds(b, closure, low, transitive);
        bounds(b, next, low, high);
    }

    @Test public void mutableRelationPredicatesRetainTheirValidation() {
        for (int kind = 0; kind < 4; kind++) {
            Universe u = new Universe(List.of("a", "b"));
            var f = u.factory();
            PardinusBounds b = new PardinusBounds(u);
            Relation edge = kind == 3 ? Relation.binary("edge") : Relation.binary_variable("edge");
            Relation nodes = kind == 3 ? Relation.unary_variable("nodes") : Relation.unary("nodes");
            Relation first = Relation.unary("first"), last = Relation.unary("last");
            b.boundExactly(edge, f.setOf(f.tuple("a", "b")));
            b.boundExactly(nodes, f.allOf(1));
            b.boundExactly(first, f.setOf("a"));
            b.boundExactly(last, f.setOf("b"));
            Formula predicate = kind == 0 ? edge.acyclic() : kind == 2 ? edge.totalOrder(nodes, first, last)
                    : edge.function(nodes, nodes);
            b.boundExactly(Relation.unary("result"), predicate.thenElse(Expression.UNIV, Expression.NONE));
            assertThrows(InvalidMutableExpressionException.class, () -> b.resolve(new AbstractReporter() {}));
        }
    }

    @Test public void staticRelationPredicatesRemainValidInSymbolicBounds() {
        Universe u = new Universe(List.of("a", "b"));
        var f = u.factory();
        PardinusBounds b = new PardinusBounds(u);
        Relation edge = Relation.binary("edge"), result = Relation.unary("result");
        b.boundExactly(edge, f.setOf(f.tuple("a", "b")));
        b.boundExactly(result, edge.acyclic().thenElse(Expression.UNIV, Expression.NONE));
        b.resolve(new AbstractReporter() {});
        bounds(b, result, f.allOf(1), f.allOf(1));
    }

    private static TupleSet subset(Universe u, int mask) {
        TupleSet result = u.factory().noneOf(1);
        for (int bit = 0; bit < u.size(); bit++)
            if ((mask & (1 << bit)) != 0) result.add(u.factory().tuple(u.atom(bit)));
        return result;
    }

    @Test public void nonExactBoundsRetainBothAdditionalConstraints() {
        Universe u = new Universe(List.of("a", "b"));
        var f = u.factory();
        PardinusBounds b = new PardinusBounds(u);
        Relation lower = Relation.unary("lower"), upper = Relation.unary("upper"), r = Relation.unary("r");
        b.bound(lower, f.noneOf(1), f.setOf("a"));
        b.bound(upper, f.setOf("a"), f.allOf(1));
        b.bound(r, lower, upper);
        Formula extra = b.resolve(new AbstractReporter() {});
        bounds(b, r, f.noneOf(1), f.allOf(1));
        // Exhaust every assignment allowed by the resolved concrete bounds.
        for (int low : List.of(0, 1)) for (int high : List.of(1, 3)) for (int value = 0; value < 4; value++) {
            Instance instance = new Instance(u);
            instance.add(lower, subset(u, low));
            instance.add(upper, subset(u, high));
            instance.add(r, subset(u, value));
            assertEquals((low & ~value) == 0 && (value & ~high) == 0, new Evaluator(instance).evaluate(extra));
        }
    }

    @Test public void nestedDifferencesFlipBoundPolarityTwice() {
        Universe u = new Universe(List.of("a", "b", "c"));
        var f = u.factory();
        PardinusBounds b = new PardinusBounds(u);
        Relation x = Relation.unary("x"), y = Relation.unary("y"), z = Relation.unary("z");
        Relation result = Relation.unary("result");
        b.bound(x, f.setOf("a", "b"), f.allOf(1));
        b.bound(y, f.setOf("a"), f.setOf("a", "b"));
        b.bound(z, f.setOf("a"), f.setOf("a", "c"));
        b.boundExactly(result, x.difference(y.difference(z)));
        b.resolve(new AbstractReporter() {});
        bounds(b, result, f.setOf("a"), f.allOf(1));
    }

    @Test public void symbolicBoundsSurviveTemporalSplittingAndMerging() {
        Universe u = new Universe(List.of("a", "b"));
        var f = u.factory();
        PardinusBounds original = new PardinusBounds(u);
        Relation x = Relation.unary("x"), y = Relation.unary("y"), union = Relation.unary("union");
        Relation changing = Relation.unary_variable("changing"), next = Relation.unary_variable("next");
        original.boundExactly(x, f.allOf(1));
        original.boundExactly(y, f.setOf("b"));
        original.boundExactly(union, x.union(y));
        original.bound(changing, f.setOf("a"), f.allOf(1));
        original.boundExactly(next, changing.prime());
        PardinusBounds split = PardinusBounds.splitAtTemporal(original);
        assertFalse(split.relations().contains(changing));
        assertFalse(split.relations().contains(next));
        split.resolve(new AbstractReporter() {});
        bounds(split, union, f.allOf(1), f.allOf(1));
        PardinusBounds merged = new PardinusBounds(u);
        merged.merge(split.amalgamated());
        merged.merge(split);
        merged.resolve(new AbstractReporter() {});
        bounds(merged, union, f.allOf(1), f.allOf(1));
        bounds(merged, next, f.setOf("a"), f.allOf(1));
    }

    private static CompModule parse(String text) throws Err {
        return CompUtil.parseEverything_fromString(A4Reporter.NOP, text);
    }

    @Test public void overloadedFieldsEarlierDeclarationsAndBodiesResolve() throws Exception {
        CompModule m = parse("""
                sig A { f: set A, g: set f }
                sig B { f: set B }
                fun selected: A -> A { A <: f }
                fact { no A.f and no B.f and no A.g }
                assert empty { no selected }
                run {} for 2
                check empty for 2
                """);
        for (var command : m.getAllCommands()) {
            var answer = TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, m.getAllReachableSigs(), command, options(true));
            assertEquals(!command.check, answer.satisfiable());
        }
    }

    @Test public void privateImportedFieldsStayInvisible() throws Exception {
        var library = files.newFile("library.als").toPath();
        Files.writeString(library, """
                module library
                sig Visible { exposed: set Visible, private hidden: set Visible }
                private sig Secret { secret: set Visible }
                """);
        var main = files.newFile("main.als").toPath();
        Files.writeString(main, "open library as lib\nfact { no lib/Visible.exposed }\nrun {}\n");
        CompUtil.parseEverything_fromFile(A4Reporter.NOP, new HashMap<>(), main.toString());
        for (String name : List.of("hidden", "secret")) {
            Files.writeString(main, "open library as lib\nfact { no " + name + " }\nrun {}\n");
            try {
                CompUtil.parseEverything_fromFile(A4Reporter.NOP, new HashMap<>(), main.toString());
                fail("Imported private field became visible: " + name);
            } catch (Err expected) {
                assertTrue(expected.toString(), expected.toString().contains("cannot be found"));
            }
        }
    }

    @Test public void fieldIndexDoesNotOutliveParsing() throws Exception {
        CompModule m = parse("sig A {}\nrun {}\n");
        var a = m.getAllReachableSigs().stream().filter(s -> s.label.equals("this/A")).findFirst().orElseThrow();
        var added = a.addField("late", a);
        assertEquals(added.type(), m.parseOneExpressionFromString("late").type());
    }

    @Test public void metaFieldsRemainAvailable() throws Exception {
        CompModule m = parse("sig A { r: set A }\nrun { some A$ and some A$r } for 2\n");
        assertTrue(TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, m.getAllReachableSigs(),
                m.getAllCommands().get(0), options(true)).satisfiable());
    }

    @Test public void userValueFieldDoesNotConflictWithMetadata() throws Exception {
        CompModule m = parse("one sig A { value: set A }\nrun { some A$ and some A$value and some A.value } for 1\n");
        assertTrue(TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, m.getAllReachableSigs(),
                m.getAllCommands().get(0), options(true)).satisfiable());
    }

    @Test public void appendedFactsAndDefinedFieldsResolve() throws Exception {
        CompModule m = parse("sig A { f: set A, g = f } { no f }\nrun { some A and no A.g } for 2\n");
        assertTrue(TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, m.getAllReachableSigs(),
                m.getAllCommands().get(0), options(true)).satisfiable());
    }

    @Test public void failedResolutionDoesNotLeaveAStaleFieldIndex() throws Exception {
        var file = files.newFile("invalid.als").toPath();
        Files.writeString(file, "sig A {}\nfact { no missing }\nrun {}\n");
        // Retain the unresolved root so its cleanup can be checked after typechecking fails.
        var read = CompUtil.class.getDeclaredMethod("parseRecursively", List.class, java.util.Map.class,
                java.util.Map.class, edu.mit.csail.sdg.alloy4.Pos.class, String.class, CompModule.class,
                String.class, java.util.Set.class, int.class);
        read.setAccessible(true);
        CompModule m = (CompModule) read.invoke(null, new java.util.ArrayList<>(), new HashMap<>(), new HashMap<>(),
                new edu.mit.csail.sdg.alloy4.Pos(file.toString(), 1, 1), file.toString(), null, "",
                new java.util.LinkedHashSet<>(), 1);
        var resolve = CompModule.class.getDeclaredMethod("resolveAll", A4Reporter.class, CompModule.class);
        resolve.setAccessible(true);
        var error = assertThrows(InvocationTargetException.class, () -> resolve.invoke(null, A4Reporter.NOP, m));
        assertTrue(String.valueOf(error.getCause()), error.getCause() instanceof Err);
        var a = m.getAllReachableSigs().stream().filter(s -> s.label.equals("this/A")).findFirst().orElseThrow();
        var added = a.addField("late", a);
        assertEquals(added.type(), m.parseOneExpressionFromString("late").type());
    }

    @Test public void transitiveImportsRespectPrivateOpens() throws Exception {
        var leaf = files.newFile("leaf.als").toPath();
        var middle = files.newFile("middle.als").toPath();
        var main = files.newFile("top.als").toPath();
        Files.writeString(leaf, "module leaf\nsig Leaf { exposed: set Leaf }\n");
        Files.writeString(main, "open middle\nfact { no exposed }\nrun {}\n");
        Files.writeString(middle, "module middle\nopen leaf\n");
        CompUtil.parseEverything_fromFile(A4Reporter.NOP, new HashMap<>(), main.toString());
        Files.writeString(middle, "module middle\nprivate open leaf\n");
        var error = assertThrows(Err.class,
                () -> CompUtil.parseEverything_fromFile(A4Reporter.NOP, new HashMap<>(), main.toString()));
        assertTrue(error.toString(), error.toString().contains("cannot be found"));
    }

    private static A4Options options(boolean inference) {
        A4Options o = new A4Options(); o.solver = SATFactory.DEFAULT;
        o.inferPartialInstance = inference; o.noOverflow = true;
        return o;
    }

    @Test public void completeStaticAndTemporalEnumerationAgreeWithAndWithoutInference() throws Exception {
        for (boolean inference : List.of(false, true)) {
            for (String source : List.of("one sig A { r: set A }\nrun {} for 1\n", """
                    one sig A { var r: set A }
                    fact { always (r' = (A -> A) - r) }
                    run {} for 1 but 2..2 steps
                    """)) {
                CompModule m = parse(source);
                var answer = TranslateAlloyToKodkod.execute_command(A4Reporter.NOP, m.getAllReachableSigs(),
                        m.getAllCommands().get(0), options(inference));
                int count = 0;
                while (answer.satisfiable() && count < 8) { count++; answer = answer.next(); }
                assertEquals(source, 2, count);
                assertFalse(source, answer.satisfiable());
            }
        }
    }
}
