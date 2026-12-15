import Mregs.Budget
import Mregs.Checks

/-! Minted v2.0.0 (27 pages), p. 3. See Section 1.2 on pp. 2–3.
The two protocol limits in (2) use only a common signed net vector. -/
noncomputable section
namespace Mregs

universe u

/-- Theorem A for a list of arbitrary finite-dimensional triples. -/
theorem three_qubit_net {k : ℕ} (g : Fin k → Register) :
    Finite {d // ∃ z, NetTwoSided g (family d) z} ∧
    Nat.card {d // ∃ z, NetTwoSided g (family d) z} ≤ k ∧
    ¬ ∀ ψ : Vectors Bool Bool Bool, ∃ z, NetTwoSided g (wire ψ.val ψ.property) z := by
  refine ⟨(net_count g).1,(net_count g).2,fun h => ?_⟩
  obtain ⟨i,hi⟩ := missed_net g
  exact hi (h ⟨records (testPoint i),records_unit (testPoint i).property⟩)

/-- The printed cardinal bound, with finiteness explicit. -/
theorem three_qubit {k : ℕ} (g : Fin k → Register) :
    Finite {d // ∃ z, NetTwoSided g (family d) z} ∧
    Nat.card {d // ∃ z, NetTwoSided g (family d) z} ≤ k :=
  ⟨(three_qubit_net g).1,(three_qubit_net g).2.1⟩

/-- Corollary 1.1. No finite set of triples is a minimum-cardinality
ordinary reversible generating set for all pure three-qubit states. -/
theorem no_finite_mregs : ¬ ∃ S : Set Register, S.Finite ∧ MREGS ThreeQubits S := by
  rintro ⟨S,hS,hm⟩
  exact no_finite_regs hS hm.1

/-- Theorem B. One family belongs to the class of Section 1.2 and has
independent profiles. Include (17) and the explicit uniform trace bound. -/
theorem additive_measures :
    ∃ E : Parameter → Register → ℝ,
      (∀ p, Tests.{u} (E p)) ∧
      LinearIndependent ℝ (fun d p => E p (family d)) ∧
      (∀ d p, E p (family d) = curve d.val p.val) ∧
      (∀ p (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
          [DecidableEq B] [DecidableEq C] (ψ φ : Vectors A B C),
          halfTrace (ket ψ.val - ket φ.val) < δ →
          |E p (wire ψ.val ψ.property) - E p (wire φ.val φ.property)| ≤
            ε * (1 + fullBits A B C)) ∧
      (∀ p {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
        [DecidableEq B] [DecidableEq C] (ψ φ : Vectors A B C),
        |E p (wire ψ.val ψ.property) - E p (wire φ.val φ.property)| ≤
          2 * penalty (fullBits A B C) (halfTrace (ket ψ.val - ket φ.val))) := by
  refine ⟨fun p => measureE p,measure_tests,measure_independent,measure_family,
    fun p _ => uniform_printed p,?_⟩
  intro p A B C _ _ _ _ _ _
  exact continuity_printed p

end Mregs
