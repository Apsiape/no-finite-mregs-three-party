import Mregs.Network

/-! Complete positivity yields a finite Kraus refinement. The proof applies
the ampliation to an unnormalized maximally entangled projector, factors
the result, and recovers the input map on all matrix units. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

abbrev Sq (A : Type) := Matrix A A ℂ
abbrev Channel (A D : Type) := Sq A →ₗ[ℂ] Sq D
abbrev Joint (A B C : Type) := Op (A × B) C

def amplify (Φ : Channel A D) (T : Op I A) : Op I D :=
  .of fun i j => Φ (.of fun a b => T (i.1,a) (j.1,b)) i.2 j.2

def CP (Φ : Channel A D) :=
  ∀ (I : Type) [Fintype I] (T : Op I A), T.PosSemidef → (amplify Φ T).PosSemidef

structure Operation (Φ : J → Channel A D) : Prop where
  cp : ∀ j, CP (Φ j)
  total : ∀ T, ∑ j, (Φ j T).trace = T.trace

omit [Fintype A] [Fintype D] [DecidableEq D] in
theorem choi_entry (Φ : Channel A D) (a b : A) (d e : D) :
    amplify Φ (ket (1 : Sq A)) (a,d) (b,e) = Φ (single a b 1) d e := by
  have he : Matrix.of (fun i k => ket (1 : Sq A) (a,i) (b,k)) = single a b 1 := by
    ext i k
    simp [ket,vec,vecMulVec_apply,Matrix.one_apply,single_apply,ite_and,apply_ite (starRingEnd ℂ)]
    split_ifs <;> simp_all
  rw [← he]
  rfl

omit [DecidableEq D] [Fintype D] in
theorem basis_recovers {Φ : Channel A D} {K : I → Matrix D A ℂ}
    (h : ∀ a b, Φ (single a b 1) = ∑ i, pushOp (K i) (single a b 1))
    (T : Sq A) : Φ T = ∑ i, pushOp (K i) T := by
  have he : T = ∑ a, ∑ b, T a b • single a b (1:ℂ) := by
    ext; simp [Matrix.sum_apply,single_apply,ite_and]
  rw [he]
  simp only [map_sum,map_smul,h,Finset.smul_sum]
  rw [Finset.sum_comm (γ := I)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem kraus_exists {Φ : Channel A D} (h : CP Φ) :
    ∃ K : A × D → Matrix D A ℂ, ∀ T, Φ T = ∑ i, pushOp (K i) T := by
  have hp := h A _ (ket_ps (1 : Sq A))
  obtain ⟨W,hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  let K (i : A × D) : Matrix D A ℂ := .of fun d a => star (W i (a,d))
  refine ⟨K,basis_recovers ?_⟩
  intro a b
  ext d e
  rw [← choi_entry,hW,star_eq_conjTranspose,mul_apply]
  simp [K,Matrix.sum_apply,push_apply,mul_apply,conjTranspose_apply,single_apply,ite_and]

theorem operation_kraus {Φ : J → Channel A D} (h : Operation Φ) :
    ∃ K : J × (A × D) → Matrix D A ℂ, Complete K ∧
      ∀ j T, Φ j T = ∑ i, pushOp (K (j,i)) T := by
  choose V hv using fun j => kraus_exists (h.cp j)
  let K (i : J × A × D) := V i.1 i.2
  refine ⟨K,?_,hv⟩
  have hh (T : Sq A) : ((∑ i, (K i)ᴴ * K i) * T).trace = T.trace := by
    have ht := h.total T
    simp only [hv,trace_sum,push_apply,trace_mul_cycle (V _ _) T] at ht
    simpa only [Finset.sum_mul,trace_sum,Fintype.sum_prod_type,K] using ht
  unfold Complete
  ext a b
  have he := hh (single b a 1)
  rw [trace_mul_single,← Matrix.one_mul (single b a 1),trace_mul_single] at he
  simpa using he

end Mregs
