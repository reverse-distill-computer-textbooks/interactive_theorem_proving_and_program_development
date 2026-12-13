# Start here

*Interactive Theorem Proving and Program Development* is about writing programs and precise specifications in a shared language, then checking that the proof really establishes the specification. Its 2004 examples use Coq. This companion’s original executable proof uses modern Rocq; commands in the book may need porting.

## A route through the chapters

Start with judgments: which terms are in scope, what their types are, and what changes when a binder introduces a hypothesis. In chapters 6–8, compare recursion on data with induction on evidence. In chapters 9–12, look for the boundary between a program, its specification, and any runtime effects it will acquire after extraction. The last four chapters cover infinite objects, inductive rules, termination beyond structural recursion, and reflection.

The [author-hosted contents](https://www.labri.fr/perso/casteran/CoqArt/coqart-toc.pdf) supplies the exact numbered order and depths. Some headings use shorter labels. Each chapter teaches its material on its own: rules, modern Rocq/Coq code with proof states, worked examples, exam traps, a cheat sheet and practice problems with complete proof scripts. The case studies and exercises are original; the book's own exercises and full development are not reproduced.

## Lab: stable selection across batches

A sensor reader keeps values of at least 5. It must not reorder a batch or delete repeated readings. Can two workers filter adjacent batches independently and then append their outputs? The first theorem states that the result exactly matches filtering the concatenated input. The second shows that reapplying the same deterministic predicate leaves the filtered output unchanged.

![Two paths through stable selection: join then select, or select each batch then join.](assets/stable-selection.svg)

- [Rocq definition and proofs](examples/Select.v)
- [Python model and demo](examples/select_readings.py)
- [Rust model and demo](examples/select_readings.rs)

The Rocq proofs use induction on a list and case analysis on the predicate’s Boolean value, and require no axioms. The `keep` parameter is a mathematical function, not a mutable service or an effectful callback. The Python/Rust programs test a fixed threshold on bounded input families; they neither prove the theorem nor handle predicate side effects. Compare [inductive data](chapters/06.md) and [specifications](chapters/09.md) to see why this is an equation about entire lists, not just an output-length check.
