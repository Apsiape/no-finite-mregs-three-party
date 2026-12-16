# Three-party entanglement in Lean

This project verifies Theorem A, Corollary 1.1 and Theorem B of *Pure three-qubit entanglement already needs infinitely many currencies*. The statements are identical in versions 2.0.0 and 2.1.0 of the paper, and the page references hold for both. Version 2.1.0 adds Appendix B on this verification and one sentence in Section 1.2 stating the general-outcome reading used here. The three statements are on p. 3. Start with [MainResults.lean](Mregs/MainResults.lean) and the [definitions of the tests](Mregs/Tests.lean).

A list of length \(k\) admits at most \(k\) distinct overlaps, even with signed net rates, oscillating gross counts and generators of arbitrary finite dimensions. The proof rules out **every finite ordinary generating set** for pure three-qubit states. The measures in Theorem B work on all finite formats, including when the output format depends on the classical result.

[Verification receipt](RECEIPT.md) · [Statement review](STATEMENTS.md) · [Proof choices](PROOF-CHOICES.md)

## Scope

| Minted result | Status | Lean entry point |
|---|---|---|
| Section 1.2 and (2), pp. 2–3 | Proved for independent block sequences and bounded gross counts | [NetLeg, NetTwoSided, twoSided_net](Mregs/Net.lean), [ChannelArrow](Mregs/ChannelCount.lean) |
| Theorem A, p. 3, proof pp. 13–14 | Proved, including finiteness and the cardinal bound | [three_qubit and three_qubit_net](Mregs/MainResults.lean), [analogue of (20)](Mregs/Net.lean) |
| Explicit missed overlap and attainment, p. 3 | Proved, including \(k=0\) | [missed_net](Mregs/Repertoire.lean), [sharp_net, family_injective](Mregs/Checks.lean) |
| Corollary 1.1, p. 3 | Proved as a separate set statement | [no_finite_mregs](Mregs/MainResults.lean), [Ordinary, FromSet, REGS, MREGS and no_finite_regs](Mregs/Repertoire.lean) |
| Theorem B, p. 3, proof pp. 14–15 | Proved with membership, independence, exact values and explicit continuity | [additive_measures](Mregs/MainResults.lean), [Tests, measure_tests](Mregs/Tests.lean) |
| Adaptive LOCC, branch-dependent formats, finite flags and general outcomes, pp. 3, 15 | Proved, including integrability | [FlagCircuit](Mregs/Flags.lean), [labelled_average_formats](Mregs/SupportTests.lean), [GeneralLOCC](Mregs/OutcomeLaw.lean), [average_integral_formats](Mregs/Exhaustion.lean) |
| (1), (5), (7), (10), pp. 2, 7–9 | Proved for the comparison used here | [Amplitudes](Mregs/Physical.lean), [spectral reduction](Mregs/Jensen.lean), [entropy](Mregs/Entropy.lean), [decompositions](Mregs/Atoms.lean) |
| Lemmas 3.1–3.3, pp. 7–9 | Needed local, spectator and asymptotic implications proved | [Data processing](Mregs/Processing.lean), [local branches](Mregs/Local.lean), [modulus](Mregs/Modulus.lean), [trace norm](Mregs/TraceNorm.lean), [whole output](Mregs/Whole.lean) |
| Lemma 4.1 and (11), p. 10, Lemma 4.2 and (12)–(14), pp. 10–11 | Proved | [Cost](Mregs/Cost.lean), [instrument costs](Mregs/Instrument.lean), [comparison weights](Mregs/Budget.lean), [certificate](Mregs/Certificate.lean), [Bell directions](Mregs/Bell.lean) |
| Lemma 5.1 and Proposition 5.2, pp. 11–12 | Proved with arbitrary spectators | [Compression](Mregs/Compression.lean), [exact calculation](Mregs/Exact.lean), [density and pure statements](Mregs/Physical.lean) |
| Lemma 6.1 and Corollary 6.2, pp. 12–13 | Proved | [Integral bounds](Mregs/Integral.lean), [asymptotics and independence](Mregs/Independence.lean) |
| Lemma 6.3, p. 13, and (21), p. 14 | Finite-box shift estimate and simultaneous limit proved by the ultrafilter route | [Boxes](Mregs/Boxes.lean), [global family](Mregs/Reindex.lean) |
| Named external theorem premises | None | The local data-processing, finite Kraus representation and qubit transfers are derived in Lean |
| Still open in the three selected statements | None | See the [item-by-item review](STATEMENTS.md) for the precise operational interpretation |
| Outside the verification | Excluded | Theorems C and D, Lemma 7.3, Corollaries 7.1, 7.2 and 7.4, Sections 8–11 including Corollaries 9.3, 11.4 and 11.5, the continuum-cardinality remark and later applications |

## Reading the proof

**Physical registers.** A pure [input](Mregs/Systems.lean) is a normalized complex array with \(AB\) as the row index and \(C\) as the column. Local coordinate permutations implement reassociation and reordering. Local unitaries are allowed moves. The [family](Mregs/Reindex.lean) is the Bell expansion in (1) on the printed parties. [Pure distance](Mregs/TraceNorm.lean) is proved equal to half the trace norm of the projector difference.

**Protocols.** [Circuits](Mregs/Circuit.lean) operate on unnormalized density matrices. The local maps are completely positive with trace-preserving sum. Every result has its own continuation. The [Choi argument](Mregs/Choi.lean) gives a finite Kraus family, and [refinement](Mregs/Refine.lean) preserves the labelled matrices. There is no uniform bound on the finite depths or classical alphabets. Each of the [six directed routes](Mregs/Links.lean) sends one Boolean coordinate. A bound of \(q\) qubits on every path can be paid by \(q\) Bell pairs on each link. The total price is sublinear for a sublinear budget. Trace closure and the vanishing error in (2) concern all designated registers together.

**Signed accounting.** The additive measures give the analogue of (20)
\[
  E_p(\psi)=\sum_i z_i E_p(g_i).
\]
On each leg, compactness gives a subsequence of the bounded borrowing rates. If its limit is \(y\), the other vector tends to \(z+y\). Applying [arrow_limit](Mregs/Accounting.lean) and subtracting cancels \(y\) on that leg. The other leg can have a different limit. The resulting opposite inequalities have the same signed right side. No common rounding, padding or matching of gross limits is used. [Checks](Mregs/Checks.lean) includes an identity exchange with arbitrary bounded loans and a separate example with net \((-1,1)\).

**Sets and lists.** Every profile produced by a list lies in the image of one linear map from \(\mathbb R^k\). Independence gives the bound and a missed overlap among \(j/(k+2)\), \(1\le j\le k+1\). For a finite repertoire the proof enumerates the set once and sums the coefficients of any repeated entry of a target's chosen sublist. That puts all the profiles in the same image even when different targets use different sublists. The identity repertoire generates its target class.

**Construction.** The logarithmic objective enforces support at zero eigenvalues. Weighted decompositions, local instruments and the spectral reduction yield the comparison estimates. Compression in the two Bell directions gives the exact spectator increments. Mixing controls the increment uniformly in spectator size. A common ultrafilter limit of finite-box averages of the same kind replaces the diagonal subsequence of (21). Both the finite directions and the side length grow. A unit shift cancels all but the boundary faces, giving additivity. Constant increments give the GHZ value and (17). Equations (18)–(19) separate the largest overlap in a finite relation.

**General outcomes.** The output space is the disjoint union over triples of natural dimensions. For an arbitrary probability space, every finite family of disjoint measurable events with one format per event can be requested as flags. Their unnormalized density matrices must be approximated simultaneously. The definition uses matrix entries through real linear tests and has no reference to \(E_p\). Unrequested outcomes can be ignored. Finite adaptive instruments propagate any linear lower bound for \(E_p\) on pure outputs. In each format such bounds approximate the value at every pure state. A countable family suffices. Selecting the first sufficiently accurate nonnegative bound gives a measurable partition. Every finite subcollection satisfies the input bound. Exhaustion proves finite integrability and the asserted inequality without a dimension moment assumption. The earlier [fixed-format law](Mregs/Measures.lean) and [coarse flag](Mregs/Coarse.lean) theorems remain available.

## Reproduction

**Quick check from a fresh clone.** In this folder, with elan installed, run

```bash
lake exe cache get
lake build
lake build Challenge
lake env lean Audit.lean
```

The first command downloads the prebuilt Mathlib at the pinned commit. The second compiles the 61 project modules and the default target `Solution`. The third compiles the statement file, which imports only Mathlib. The fourth prints the axioms of all 571 targets, which must be `propext`, `Classical.choice` and `Quot.sound` only. [CLEAN-CLONE.md](CLEAN-CLONE.md) records the v2.1.0 clean build with resource flags on the axiom check. All Lean sources match v2.1.2. Of the 80 files in `scripts/reference.sha256`, only `scripts/env.sh` differs from v2.1.2. Its fallback uses the current user’s Elan directory. The archived evidence retains the hashes from the recorded runs.

**Full acceptance.** The comparator and both kernel replays need further tools. Use the pinned Lean 4.35.0 toolchain, prebuilt Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` and the matching comparator distribution including `leanexport`, `leanchecker` and `nanoda_bin`. This package excludes `.lake`. The wrappers in `scripts/env.sh` look for the toolchain at `.lake/sdk` (a link to the Lean 4.35.0 toolchain directory suffices) and otherwise at the elan path set there. They also expect the built cache in `.lake/packages`, bubblewrap at `.lake/bin/bwrap`, a Python 3 executable or link at `.lake/bin/python`, and directories `.lake/home`, `.lake/tmp` and `.lake/sdk`. Use a context permitting the read-only mounts. Retain the shared dependencies read-only. No dependency build is required.

From the project root, with the project build directory `.lake/build` absent, run

```bash
sha256sum -c SHA256SUMS --quiet
bash scripts/accept.sh
```

The clean check verifies [the source freeze](scripts/reference.sha256) before and after compilation. It gates builds on at least 8 GB available memory and no competing Lean process. It sets `LEAN_NUM_THREADS=1` and uses `-j1 -M6144`. Current logs go to `.lake/accept` and full exports to `.lake/audit`. Archived [evidence](evidence/05-minted/stages.log) stays unchanged.

The [generator](scripts/gen_challenge.py) uses [the module order](scripts/modules.txt) to produce the modular [solution](Solution.lean), standalone [challenge](Challenge.lean), target list, comparator configuration and axiom queries. The comparator checks two compilations of shared source. The [independent comparison](scripts/compare_exports.py) also follows definitions in the signatures. Neither comparison decides whether a physical definition is faithful to the manuscript. That correspondence is documented separately.

## Checking the arXiv copy

Run `sha256sum -c SHA256SUMS` in this directory to verify the files as distributed.
The arXiv package omits the six zero-byte `nanoda.log` files because upload processing can discard empty files.
The proof sources, scripts, nonempty evidence and historical `prior-evidence.sha256` are unchanged.
The historical list includes five of those empty logs. To check it in a fresh extraction, first restore the
empty files in the six evidence directories. From this directory, run

```sh
for dir in evidence/01-accounting evidence/02-analysis evidence/03-exact evidence/04-complete evidence/04a-local evidence/05-minted
do
    test -e "$dir/nanoda.log" || touch "$dir/nanoda.log"
done
sha256sum -c evidence/05-minted/prior-evidence.sha256
```

The [versioned preprint](https://doi.org/10.5281/zenodo.25222141) retains the original distribution.
