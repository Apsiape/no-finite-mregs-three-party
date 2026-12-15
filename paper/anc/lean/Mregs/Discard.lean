import Mregs.Normalize

/-! Entropy of tensor products and the lower spectator bound. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {R T : Op A B} {S : Op C D} {p : ℝ}

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] in
theorem grouped_star (R : Op A B) (S : Op C D) :
    star (grouped R S) = grouped (star R) (star S) := by
  ext
  simp [grouped]

def spectrum_product (s : Spectrum A B) (t : Spectrum C D) : Spectrum (A × C) (B × D) where
  U := ⟨grouped s.U.val t.U.val,by
    constructor
    · rw [grouped_star,grouped_mul,Unitary.coe_star_mul_self,Unitary.coe_star_mul_self,grouped_one]
    · rw [grouped_star,grouped_mul,s.U.property.2,t.U.property.2,grouped_one]⟩
  r i := s.r (i.1.1,i.2.1) * t.r (i.1.2,i.2.2)
  nn _ := mul_nonneg (s.nn _) (t.nn _)

theorem density_product (s : Spectrum A B) (t : Spectrum C D) :
    grouped (density s) (density t) = density (spectrum_product s t) := by
  rw [density,density,density,spect,spect,spect,← grouped_sums,
    ← (Equiv.prodProdProdComm A B C D).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  ext
  simp only [spectrum_product,grouped,of_apply,proj,vecMulVec_apply,Pi.star_apply,
    Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul,col_apply,star_mul,
    Equiv.prodProdProdComm_apply]
  ring

theorem entropy_product (h : State R) (g : State S) :
    entropy (expect (grouped R S)) = entropy (expect R) + entropy (expect S) := by
  obtain ⟨s,rfl⟩ := spectrum_exists h.ps
  obtain ⟨t,rfl⟩ := spectrum_exists g.ps
  have hh := state_product h g
  rw [density_product] at hh ⊢
  rw [entropy_formula h,entropy_formula g,entropy_formula hh,shannon,
    ← (Equiv.prodProdProdComm A B C D).sum_comp,Fintype.sum_prod_type]
  have hx : ∑ i, s.r i = 1 := (spect_trace _ _).symm.trans h.tr
  have hy : ∑ i, t.r i = 1 := (spect_trace _ _).symm.trans g.tr
  have he (x y : ℝ) : x*y * bits (x*y) = (x * bits x)*y + x * (y*bits y) := by
    by_cases ha : x=0
    · simp [ha]
    by_cases hb : y=0
    · simp [hb]
    rw [bits,bits,bits,Real.log_mul ha hb]
    ring
  change -(∑ i, ∑ j, s.r i * t.r j * bits (s.r i * t.r j)) = _
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hy,hx,
    mul_one,one_mul,neg_add,shannon]

def eraseK (C : Type) [DecidableEq C] (i : A) : Matrix C (A × C) ℂ :=
  .of fun c j => if (i,c) = j then 1 else 0

theorem erase_complete (C : Type) [Fintype C] [DecidableEq C] :
    Complete (eraseK (A := A) C) := by
  unfold Complete
  ext ⟨a,c⟩ ⟨b,d⟩
  simp [Matrix.sum_apply,mul_apply,conjTranspose_apply,eraseK,Matrix.one_apply,ite_and]
  split_ifs <;> simp_all

theorem divergence_left (hp : p ∈ Ioc (1:ℝ) 2) {I : Type} [Fintype I]
    {V : I → Matrix C A ℂ} (hV : Complete V) (hR : State R) :
    divergence p (expect (∑ i, pushOp (leftAct (V i)) R)) ≤ divergence p (expect R) :=
  divergence_single hp (left_complete B hV)
    (fun _ h => (cost_sum p _ _ (fun _ => push_psd _ h)).trans (cost_left hp hV h)) hR

theorem divergence_right (hp : p ∈ Ioc (1:ℝ) 2) {I : Type} [Fintype I]
    {V : I → Matrix D B ℂ} (hV : Complete V) (hR : State R) :
    divergence p (expect (∑ i, pushOp (rightAct (V i)) R)) ≤ divergence p (expect R) :=
  divergence_single hp (right_complete A hV)
    (fun _ h => (cost_sum p _ _ (fun _ => push_psd _ h)).trans (cost_right hp hV h)) hR


omit [DecidableEq C] [DecidableEq D] in
theorem sum_state {I : Type} [Fintype I]
    {K : I → Matrix (C × D) (A × B) ℂ} (h : Complete K) (hr : State R) :
    State (∑ i, pushOp (K i) R) :=
  ⟨posSemidef_sum _ fun _ _ => push_psd _ hr.ps,by rw [trace_sum,push_trace h,hr.tr]⟩

omit [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem push_comp {X Z : Type} [Fintype X] (M : Matrix Z B ℂ) (N : Matrix B X ℂ)
    (R : Matrix X X ℂ) : pushOp M (pushOp N R) = pushOp (M*N) R := by
  simp only [push_apply,conjTranspose_mul,Matrix.mul_assoc]

theorem erase_product (h : State R) (S : Op C D) :
    ∑ j : B, pushOp (rightAct (eraseK D j))
      (∑ i : A, pushOp (leftAct (eraseK C i)) (grouped R S)) = S := by
  have he (i : A) (j : B) :
      pushOp (tens (eraseK C i) (eraseK D j)) (grouped R S) = R (i,j) (i,j) • S := by
    ext ⟨c,d⟩ ⟨e,f⟩
    simp [push_apply,mul_apply,Fintype.sum_prod_type,tens,eraseK,conjTranspose_apply,
      grouped,apply_ite (starRingEnd ℂ)]
  simp only [map_sum,push_comp,leftAct,rightAct,tens_mul,Matrix.one_mul,Matrix.mul_one,he]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have ht := state_trace h
  rw [trace,Fintype.sum_prod_type] at ht
  simp only [diag_apply] at ht
  rw [ht,one_smul]

theorem divergence_discard (hp : p ∈ Ioc (1:ℝ) 2) (h : State R) (g : State S) :
    divergence p (expect S) ≤ divergence p (expect (grouped R S)) := by
  have hV := erase_complete (A := A) C
  have hW := erase_complete (A := B) D
  have hi := state_product h g
  have hL := divergence_left hp hV hi
  have hR := divergence_right hp hW (sum_state (left_complete (B × D) hV) hi)
  rw [erase_product h S] at hR
  exact hR.trans hL

theorem increment_bounds (hp : p ∈ Ioc (1:ℝ) 2) (h : State R) (g : State S) :
    entropy (expect R) ≤ marginal p (expect (grouped R S)) - marginal p (expect S) ∧
    marginal p (expect (grouped R S)) - marginal p (expect S) ≤ marginal p (expect R) := by
  refine ⟨?_,sub_le_iff_le_add.mpr (marginal_subadd hp h g)⟩
  rw [marginal,marginal,entropy_product h g]
  linarith only [divergence_discard hp h g]

end Mregs
