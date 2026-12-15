# Pure three-qubit entanglement already needs infinitely many currencies

Seth Douglas and Nidhal Mghirbi. Version 2.1.2, December 2026. DOI for all versions:
[10.5281/zenodo.25204142](https://doi.org/10.5281/zenodo.25204142); version 2.1.2 (the arXiv version):
[10.5281/zenodo.25224103](https://doi.org/10.5281/zenodo.25224103).

**This is a preprint. It has not been peer reviewed.**

## Abstract

Two parties can reversibly convert pure entanglement to Bell pairs at the entropy rate. In 1999 Bennett, Popescu, Rohrlich, Smolin and Thapliyal asked whether finitely many currencies suffice for more parties. We prove that no finite list suffices even for pure three-qubit states. A list of k pure states of arbitrary finite dimensions can reversibly generate at most k members of an explicit one-parameter family of Rohrlich states studied by Groisman, Linden and Popescu. We allow collective local operations with unlimited classical and sublinear quantum communication. Generators may appear on both sides at bounded rates. Only net rates must match, with vanishing trace distance on the whole output. We prove the existence of fully additive, asymptotically continuous measures monotone on average under local operations and classical communication. Their explicit values on distinct family members are linearly independent functions of a real parameter. The bound and these properties of the measures are formally verified in Lean. Their values on the three Bell pairs sum to more than two, answering a question of Vrana. The three Bell pairs, GHZ and W together cannot generate even one member reversibly. In larger dimensions we bound the loss on a round trip through any fixed list.

## What the paper proves

- **Theorem A (three qubits).** A list of k pure triples of any finite local dimensions admits a reversible exchange
  with at most k distinct members X_d (0 < d < 1) of an explicit one-parameter family of three-qubit states. This holds
  even when generators appear on both sides at bounded rates and only net rates must match.
- **Corollary 1.1.** There is no finite minimal reversible entanglement generating set (MREGS) for pure three-qubit
  states. Bennett, Popescu, Rohrlich, Smolin and Thapliyal asked in 1999 whether a finite repertoire suffices beyond two
  parties.
- **Theorem B (additive measures).** For 1 < p < 2 there exist fully additive, asymptotically continuous measures E_p,
  monotone on average under local operations and classical communication and equal to one on GHZ. Their values on the
  family are explicit, and the value curves of distinct members are linearly independent.
- **Theorems C and D** concern an antisymmetric family in growing dimensions. Theorem C excludes ordinary reversible
  generation from a fixed list in large dimensions, and Theorem D bounds the loss on a round trip through any fixed list.

## Lean verification

Theorem A, Corollary 1.1 and Theorem B are formalized in Lean 4.35.0 with Mathlib (revision 56a0058). No external
theorem enters as a hypothesis. The only axioms are propositional extensionality, classical choice and soundness of
quotients. The Lean kernel and Nanoda replay the exported proofs, and a comparator checks a statement file that imports
only Mathlib against the modular build. Appendix B of the paper and `paper/anc/lean/README.md` give the scope. Theorems C
and D and Sections 8-11 are not formalized.

## Contents and reproduction

- `no-finite-mregs-three-party-v2.1.2.pdf`: the paper (28 pages).
- `paper/`: the LaTeX source. Build with `pdflatex main.tex` (three passes). `paper/SHA256SUMS` lists every source file.
- `paper/anc/`: exact checks in Python with the standard library. Run `python -I -B run.py` there.
- `paper/anc/lean/`: the Lean project. From a fresh clone, in that folder:

  ```bash
  lake exe cache get
  lake build
  lake build Challenge
  lake env lean Audit.lean
  ```

  `CLEAN-CLONE.md` there records such a run. The README there also describes the full acceptance run with the
  comparator and both kernel replays.
- `CHANGES-2.1.2.md`: the changes in this version.

## Licensing

Text and figures: CC BY 4.0 (`LICENSE-CC-BY-4.0.txt`). Programs in `paper/anc/`, including the Lean project: MIT License
(`LICENSE-MIT.txt`).

## Citation

See `CITATION.cff`, or cite the DOI above.
