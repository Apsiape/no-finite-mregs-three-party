# Clean-clone build

A fresh clone of this repository at tag `v2.1.0` (commit `5a80cbdd2665e65c5a0981f651b2941f83bddc5d`) was built on
14 December 2026, as an outside user would build it. The run used a new directory with an empty home and cache, so
Mathlib came from the public cache. No build products from earlier runs were present. The machine was Linux x86_64.

Toolchain: elan 4.2.4, Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Lake 5.0.0. Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

| Step | Command | Result |
|---|---|---|
| Checksums | `sha256sum -c SHA256SUMS` and `sha256sum -c scripts/reference.sha256` | Both pass. The clone had no `.lake` directory. |
| Source scan | search for `sorry`, `admit`, `native_decide` and `ofReduceBool` | None found |
| Mathlib | `lake exe cache get` | Exit 0. 9,031 files from the Mathlib cache. No Mathlib module compiled from source. |
| Build | `lake build` | Exit 0. The 61 project modules and `Solution` compiled (3,091 jobs). |
| Statement file | `lake build Challenge` | Exit 0 (3,030 jobs) |
| `sorry` warnings | both builds | 0 |
| Axioms | `lake env lean -j1 -M6144 Audit.lean` | Exit 0. 571 targets. Their axioms are exactly `propext`, `Classical.choice` and `Quot.sound`. |

Version 2.1.1 changes only documents in this folder: `README.md` and this file. The Lean sources, scripts, lakefile,
manifest and toolchain file are byte-identical, as `scripts/reference.sha256` confirms.
