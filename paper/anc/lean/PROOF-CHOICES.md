# Formal reading and proof choices

This project uses the signed exchange and allows the output format to depend on the branch. All three selected results refer to the 27-page version 2.0.0, whose statements version 2.1.0 keeps. No false statement or missing hypothesis was found in this scope. No change to the printed conclusions is required.

## Net rates and list support

Making the gross limits coincide by padding is unnecessary for the count. The [net proof](Mregs/Net.lean) extracts just a borrowing-rate subsequence on each leg. The net limit then gives the other gross limit. The borrowing vector cancels within that leg. This avoids any extra assertion about padding a channel in trace closure.

The original abstract `count` theorem consumes the earlier gross-rate exchange predicate. It is kept intact, and the new proof is factored through membership of the profile in the image of a linear map. This also handles finite sublists of a set, including repeated list entries. The single finite sublist in `FromSet` is fixed before both sequences and can depend on the target.

A theorem about ordinary generation from one fixed list would not suffice. [Corollary 1.1](Mregs/MainResults.lean) instead excludes finite sets using actual cardinal comparison for minimality. [no_finite_regs](Mregs/Repertoire.lean) proves the stronger obstruction before minimality is used. In particular there is no need to infer the existence of a minimum by a separate well-ordering argument.

## Output formats and the meaning of a general instrument

One could instead embed each output format by local isometries. This proof works directly with a dependent family of matrix spaces. Standard coordinates of dimensions \(a,b,c\) are sufficient, since choosing local coordinates just represents the state. The finite protocol may apply a different continuation at every classical result. A leaf at flag \(j\) returns its matrix in that flag's own format. A leaf that is dropped contributes zero to the requested subinstrument. This is how one keeps a finite selection of events without needing to value the rest.

For a general instrument the finite-record criterion in [GeneralLOCC](Mregs/OutcomeLaw.lean) uses the closure specified in Section 1.2 and the measurable cells on p. 15. Choose any finite collection of disjoint measurable events, each with a fixed output format. For one input and tolerance a single finite adaptive CP tree approximates all the corresponding subnormalized blocks. Each block is specified by its integrals against all real trace pairings. This is a matrix integral in finite dimensions. The requirement concerns only the output law and matrix operations. It does not involve any entanglement measure.

The formal condition expresses precisely the operational data used for the printed inequality. It makes no claim about equivalences between other topologies on channels, protocol descriptions on infinite trees or convergence uniformly over all input states. Version 2.1.0 of the paper states this reading in Section 1.2, after “Use an integral for general outcomes”:

> Then the output must depend measurably on the outcome. For any finite collection of disjoint measurable events, each with one output format, the integrals of the output projectors over these events must be simultaneous trace-distance limits of flagged outputs of finite LOCC protocols that discard all other outcomes.

This is a clarification of “with any requested classical flags” for an arbitrary probability space. The formal proof requires no bound on the number of formats, their maximum dimension, or the integral of the output dimension's logarithm.

## Why linear lower bounds suffice

The argument on p. 15 compares cells of small diameter with representative pure states. The formal proof uses linear lower bounds on each output density matrix. For a fixed format write \(P_v\) for the projector onto \(v\). Bounded uniform continuity gives \(K\) such that for every unit \(u\) the matrix
\[
  D=(E_p(v)+K)P_v-(K+\varepsilon)I
\]
satisfies \(\operatorname{Re}\operatorname{Tr}(DP_u)\le E_p(u)\), with equality up to \(\varepsilon\) at \(u=v\). The bound follows from the squared distance \(1-\operatorname{Tr}(P_vP_u)\). These matrix tests pass through forgetting a refined outcome by linearity and through the trace limit by continuity.

A countable dense sequence of lower tests exists in each finite-dimensional matrix space. Include zero. Across the countably many formats, select the first test of the correct format with a nonnegative value within \(\varepsilon\) of the supremum. [Exhaustion](Mregs/Exhaustion.lean) bounds every finite selection of these measurable cells. Countable additivity of the nonnegative integral and the supremum over finite partial sums give the full bound as \(\varepsilon\) decreases to zero. This proves integrability before using a real-valued integral. Nonintegrable functions cannot satisfy the conclusion by a default integral value.

## The two limits and the scope of the balance

* The formal proof of B takes an ultrafilter limit of finite-box averages of the same kind in place of the diagonal subsequence of (21). The finite set of directions grows along with the side length. This construction uses classical choice. The minted Section 7 gives the diagonal argument. Agreement of the two extensions at every state is neither claimed nor needed.
* The formal proof of A obtains an **analogue of (20)**. It uses \(E_p(g_i)\) in the role of the finite-list limiting vector \(v_i(p)\). Substituting the family values gives \(A_d(p)=\sum_i z_iE_p(g_i)\). This suffices for the dimension argument. It establishes no universal balance theorem for arbitrary members of the class. Lemma 7.3 stays outside the verification.
* The formal proof bounds a \(q\)-qubit budget with \(q\) Bell pairs on each of three links. The paper pays in GHZ states. Both prices are sublinear in the blocks under (2). A threshold estimate on the mean squared error suffices for the proof. The exact finite-error constant of (9) is outside the target list.

The exclusions use Theorems C and D, Lemma 7.3, Corollaries 7.1, 7.2 and 7.4 and Sections 8–11, including Corollaries 9.3, 11.4 and 11.5.
