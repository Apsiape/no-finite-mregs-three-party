# Verification receipt for minted v2.0.0

**Checkpoint 5 accepted on 14 December 2026 at 19:56:36 PST.** The project covers the three statements on p. 3 of *Pure three-qubit entanglement already needs infinitely many currencies*. See the [reference hash and pages](evidence/05-minted/paper-source.log), [scope table](README.md) and [formal reading](STATEMENTS.md).

| Result | Accepted declaration in [MainResults](Mregs/MainResults.lean) | Additional checks |
|---|---|---|
| Theorem A | `Mregs.three_qubit` and `Mregs.three_qubit_net` | Signed net balance, explicit missed point, sharpness, arbitrary bounded loans and negative-rate example |
| Corollary 1.1 | `Mregs.no_finite_mregs` | Ordinary generation on one finite sublist per target, least cardinality and the stronger `no_finite_regs` |
| Theorem B | `Mregs.additive_measures` | `Tests` membership, branch-dependent flags, integrability, exact (17), independence and uniform continuity |

## Acceptance record

The [stage log](evidence/05-minted/stages.log) starts with the project build directory absent. All 571 targets in 61 modules passed. The [source freeze](evidence/05-minted/reference.sha256) covers 80 files. Both [the initial check](evidence/05-minted/reference.log) and [the final check](evidence/05-minted/unchanged.log) verified it.

| Check | Evidence |
|---|---|
| Fresh modular build and Mathlib-only reference | [Build](evidence/05-minted/build.log) · [Challenge](evidence/05-minted/challenge.log) · [Generator](evidence/05-minted/generate.log) |
| Comparator, Lean default kernel and Nanoda | [Comparator transcript](evidence/05-minted/comparator.log) |
| Every target checked for axiom dependencies | [Target list](evidence/05-minted/targets.txt) · [Axioms](evidence/05-minted/axioms.log) |
| Independent export comparison and both fresh solution replays | [Audit transcript](evidence/05-minted/audit.log) · [Lean](evidence/05-minted/leanchecker.log) · [Nanoda configuration](evidence/05-minted/nanoda.json) |
| Resource gates and binaries | [Available memory](evidence/05-minted/memory.log) · [Toolchain](evidence/05-minted/toolchain.log) |
| Prior evidence retained | [Hashes of 81 earlier evidence files](evidence/05-minted/prior-evidence.sha256) |
| Draft appendix, two passes at 11 pt on A4 with 1.08 inch margins | [One page, zero overfull boxes](evidence/05-minted/appendix-layout.log) |

The independent audit matched all 571 signatures, following 7,192 declarations through their definitions. The full challenge and solution exports contain 51,940 and 51,948 declarations respectively. Both exports use only `propext`, `Classical.choice` and `Quot.sound`. Both separate solution replays exited zero. Nanoda runs with one thread and fails on unpermitted axioms. Its successful log may be empty. The source scan passed. The compiler emitted import-style warnings for the legacy form of the Mathlib imports. There are no named external theorem hypotheses.

The standalone and modular compilations share proof source. The comparison verifies the declarations against one another. [The statement review](STATEMENTS.md) and [proof choices](PROOF-CHOICES.md) describe the separate mathematical correspondence with the paper, including the analogue of (20) and the ultrafilter replacement for (21).

## Digests

| Artifact | SHA-256 |
|---|---|
| Minted PDF | `9afb521d7dd94e07a258ca81f3a57d332e4c41abba7cb26468a9c2c2bb360897` |
| Challenge.lean | `6d6eb6ad8f1a6a5d95ef370393e2bf0d80541f48fe8f77c9e8d6cd1b63bbb620` |
| Solution.lean | `c3cd95df864baf226ef2eaf0086a4e5a7da56592f6ac22f703f3bc05be38c72c` |
| comparator.json | `782a02f4ae234c2f794e83e0391bd26b0d56f5cc9e7305f1a8422fc331584553` |
| scripts/reference.sha256 | `f30f412230a61554630c145f692980858a8befd3e4691470c521395ee2e931cb` |
| Full challenge export | `b698c95250813a11d57a8085670d7e2093899367109a128460a45464797b7195` |
| Full solution export | `49f7c06acfe0ebc65257625cf064f676fc63c3c6078c1f8a1cf07cb2562bb655` |

## Preserved checkpoints

All times in this table are Pacific time on 14 December 2026. Counts are cumulative. The first five entries apply to the earlier draft and keep their own source hashes and target lists.

| Stage | Targets | Accepted | Evidence |
|---|---:|---:|---|
| Accounting | 7 | 16:38:16 | [Stages](evidence/01-accounting/stages.log) · [Audit](evidence/01-accounting/audit.log) |
| Analysis | 45 | 16:56:11 | [Stages](evidence/02-analysis/stages.log) · [Audit](evidence/02-analysis/audit.log) |
| Exact values | 212 | 17:33:27 | [Stages](evidence/03-exact/stages.log) · [Audit](evidence/03-exact/audit.log) |
| Local estimates | 357 | 18:13:09 | [Stages](evidence/04a-local/stages.log) · [Audit](evidence/04a-local/audit.log) |
| Draft core | 521 | 18:52:02 | [Stages](evidence/04-complete/stages.log) · [Audit](evidence/04-complete/audit.log) |
| Minted core | 571 | 19:56:36 | [Stages](evidence/05-minted/stages.log) · [Audit](evidence/05-minted/audit.log) |

Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` ran in a Linux environment. The build used `-j1 -M6144` and `LEAN_NUM_THREADS=1`. Shared prebuilt packages were hardlinked and mounted read-only. No dependency was rebuilt.

This package includes all sources, scripts, documents and evidence. Build caches and the full exports are not included. Run `sha256sum -c SHA256SUMS --quiet` at the project root to verify the delivered files. The manifest omits itself.
