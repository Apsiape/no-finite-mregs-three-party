# Pure three-qubit entanglement already needs infinitely many currencies

Seth Douglas and Nidhal Mghirbi. Version 2.2.0 (2026-12-16). [Version DOI 10.5281/zenodo.25266444](https://doi.org/10.5281/zenodo.25266444) · [arXiv:2612.23769](https://arxiv.org/abs/2612.23769) · [All versions on Zenodo](https://doi.org/10.5281/zenodo.25204142).

**This is a preprint. It has not been peer reviewed.**

## Abstract

Bennett, Popescu, Rohrlich, Smolin and Thapliyal asked whether a finite set of entangled states can reversibly generate all pure states of three parties. We prove that k pure generators of arbitrary finite local dimensions cover at most k members of a one-parameter family of three-qubit Rohrlich states. Thus no finite list suffices. Gu, Wang and Qiu (arXiv:2612.22293v1) prove the same sharp count for nonnegative supply rates, even at fixed joint trace-distance error below one. We allow generators on both sides of each conversion at bounded rates. Only the net rates must match, and they may be signed. We require vanishing trace distance on the entire output and allow collective local operations, unlimited classical communication and sublinear quantum communication. We prove the existence of fully additive, asymptotically continuous measures on pure triples that are monotone on average under local operations and classical communication. Their values on this family coincide, after reparametrization, with the linearly independent curves of Gu, Wang and Qiu. Lean verifies the count, its no-finite-list corollary and the additive-measure theorem, including the formula on the family. The sum of each measure's values on the three Bell links exceeds two, meeting Vrana's criterion. The three links together with GHZ and W fail for every interior member, even with signed exchanges. For a family of antisymmetric purifications we bound the loss on a round trip through any fixed finite list.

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

## Related work

Gu, Wang and Qiu prove the same sharp count on this family for nonnegative supply rates, even with fixed joint trace-distance error below one. See [arXiv:2612.22293v1](https://arxiv.org/abs/2612.22293v1) and the Note added on p. 25. Gu, Wang and Qiu exclude the proposed joint GHZ and Bell yield in each conversion direction.

## Lean verification

Theorem A, Corollary 1.1 and Theorem B are formalized in Lean 4.35.0 with Mathlib (revision 56a0058). No external
theorem enters as a hypothesis. The only axioms are propositional extensionality, classical choice and soundness of
quotients. The Lean kernel and Nanoda replay the exported proofs, and a comparator checks a statement file that imports
only Mathlib against the modular build. Appendix B of the paper and `paper/anc/lean/README.md` give the scope. Theorems C
and D and Sections 8-11 are not formalized.

## Contents and reproduction

- `no-finite-mregs-three-party-v2.2.0.pdf`: the paper (29 pages).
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
- `CHANGES-2.2.0.md`: the changes in this version.

## Licensing

Text and figures: CC BY 4.0 (`LICENSE-CC-BY-4.0.txt`). Programs in `paper/anc/`, including the Lean project: MIT License
(`LICENSE-MIT.txt`).

## Citation

See `CITATION.cff` or cite [the Zenodo archive](https://doi.org/10.5281/zenodo.25204142).
