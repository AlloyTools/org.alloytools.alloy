package kodkod.examples.pardinus;

import java.util.ArrayList;
import java.util.List;
import kodkod.ast.Relation;
import kodkod.engine.config.AbstractReporter;
import kodkod.instance.PardinusBounds;
import kodkod.instance.TupleSet;
import kodkod.instance.Universe;

/** Measures symbolic-bound resolution independently of SAT solving.
 * The optional argument sets the number of atoms and symbolic bounds. */
public class BoundsResolution {
    public static void main(String[] args) {
        int size = args.length == 0 ? 1000 : Integer.parseInt(args[0]);
        if (size < 1) throw new IllegalArgumentException("Size must be positive");
        List<String> atoms = new ArrayList<>();
        for (int i = 0; i < size; i++) atoms.add("a" + i);
        Universe universe = new Universe(atoms);
        PardinusBounds bounds = new PardinusBounds(universe);
        Relation source = Relation.unary("source");
        TupleSet value = universe.factory().setOf("a0");
        bounds.boundExactly(source, value);
        List<Relation> copies = new ArrayList<>();
        for (int i = 0; i < size; i++) {
            Relation copy = Relation.unary("copy" + i);
            copies.add(copy);
            bounds.boundExactly(copy, source);
        }
        long start = System.nanoTime();
        bounds.resolve(new AbstractReporter() {});
        long elapsed = System.nanoTime() - start;
        for (Relation copy : copies)
            if (!value.equals(bounds.lowerBound(copy)) || !value.equals(bounds.upperBound(copy)))
                throw new AssertionError("Incorrect bounds for " + copy);
        System.out.printf("size=%d resolve_ms=%.3f%n", size, elapsed / 1e6);
    }
}
