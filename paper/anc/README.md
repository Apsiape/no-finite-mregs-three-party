# Exact checks for three-party reversible generation

Run `python -I -B run.py` here with Python 3.11 or later. Only the standard library is used. To reproduce one result, replace `run.py` with a test name. Keep assertions enabled. The runner compares the five outputs with the corresponding text in `expected`. Its own expected output is in `expected/run.txt`.

## Curves on three qubits

* `evaluation.py` checks the cleared polynomial identities for the two Bell directions, the stationary values, the derivative numerators, the square-root Gram matrix and a rational worked example. It compares all eight amplitudes under the Rohrlich party swap and checks the Bell sum at p = 3/2. It must reject a reversed off-diagonal sign.
* `independence.py` bounds every entry and determinant for the eight matrices in the appendix. It substitutes an integer power for the amplitude ratio, brackets the root with 384 bisections, bounds logarithms by an odd-power series and rounds the lower and upper endpoints outwards. Subset expansion of the determinant uses interval addition and multiplication with exact integer endpoints. Replacing the last row by a copy of the first must give an interval containing zero. For the integral bounds the overlaps are 1/5, 2/5 and 4/5 and the exponents are 1 + 1/b for b in 2, 5, 10, 20, 40 and 64.

These computations certify finite identities and inequalities. The proofs of optimality against arbitrary spectators, independence for all distinct real overlaps, and the asymptotic statements are in the paper.

## Antisymmetric family

* `protocol.py` specifies all local tomography bases, Pauli acceptance signs and the balanced split with the conditional phase. Code labels start at zero. Normalize each sparse basis vector and choose each basis with equal probability. A crossing outcome has amplitude multiplied by one over the square root of the returned denominator.
* `verify.py` enumerates the tomography bases in dimensions 1 through 16, all axes and binary results for both Bell projectors, and all pairs, balanced subsets and orientations for even dimensions 2 through 14. It checks the three-phase average, the Bell acceptance probabilities, and the rational comparisons for the five-state exclusion and separated dimensions. It also tests scalar identities for the sharper witness and the interpolated bound in dimensions 3 through 512. It rejects both a missing phase and an incorrect Y sign. The only complex numbers used are small Gaussian integers whose intermediate values are exactly representable.
* `matrices.py` checks both signs of the partial-transpose inequalities for each of the two witnesses by rational elimination in dimensions 2 through 9, all coefficients of the four-slot permutation identity, and the corrected branch amplitudes for even dimensions 4 through 10.
* `arithmetic.py` tests the witness eigenvalue formulas in dimensions 2, 3, 4, 8, 16, 64, 256 and 1024. It enumerates the crossing counts in dimensions 2, 4, 8 and 12.

The families of rules indexed by dimension are unbounded. The finite enumerations cover every branch in the stated ranges. The dimension-independent proofs are analytic.

## Lean project

`lean/` holds the Lean 4 project that verifies Theorem A, Corollary 1.1 and Theorem B (Appendix B of the paper). Start with `lean/README.md`. In `lean/`, check `SHA256SUMS` and run `bash scripts/accept.sh` with Lean 4.35.0 and Mathlib revision 56a0058. The proofs use only propositional extensionality, classical choice and soundness of quotients.
