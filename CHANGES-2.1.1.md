# Changes in version 2.1.1

- **Rebuilding the Lean project.** Appendix B and the Lean README now give the standard commands, `lake exe cache get` and `lake build`, that rebuild the project from a fresh clone, and `lake env lean Audit.lean`, which prints the axioms of every target. The full acceptance run with the comparator and both kernel replays stays described in the README.
- **Clean-clone record.** paper/anc/lean/CLEAN-CLONE.md records a build of a fresh clone with an empty cache. All 61 project modules, the default target and the statement file compiled, with no `sorry`. The 571 targets use only `propext`, `Classical.choice` and `Quot.sound`.
- The Lean sources, the mathematics and the page numbers are unchanged from version 2.1.0.
