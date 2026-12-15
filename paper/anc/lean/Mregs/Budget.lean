import Mregs.TraceNorm

/-! Lemma 4.1 for completely positive instruments, with the retained
classical labels, changing dimensions, and explicit comparison weights. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

def actFirst (Φ : Channel A C) (T : Op A B) : Op C B :=
  .of fun i j => Φ (.of fun a b => T (a,i.2) (b,j.2)) i.1 j.1

variable {T : Op A B} {p : ℝ}

omit [DecidableEq A] [DecidableEq C] [Fintype C] in
theorem left_lift (T : Op A B) (K : Matrix C A ℂ) :
    actFirst (pushOp K) T = pushOp (leftAct K) T := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [actFirst,push_apply,leftAct,tens,mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    conjTranspose_apply,apply_ite (starRingEnd ℂ)]

omit [DecidableEq B] [DecidableEq D] [Fintype D] in
theorem right_lift (T : Op A B) (K : Matrix D B ℂ) :
    amplify (pushOp K) T = pushOp (rightAct K) T := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [amplify,push_apply,rightAct,tens,mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    conjTranspose_apply,apply_ite (starRingEnd ℂ)]

omit [DecidableEq A] [DecidableEq B] in
theorem budget (hp : p ∈ Ioc (1:ℝ) 2) (h : T.PosSemidef) :
    ∃ R, Ball p R ∧ T = cost p T • R := by
  rcases (cost_nn p h).eq_or_lt with he|he
  · have ht := le_antisymm ((cost_trace hp h).trans he.ge)
      (Complex.nonneg_iff.mp h.trace_nonneg).1
    have hz := h.trace_eq_zero_iff.mp (by rw [trace_real h,ht,Complex.ofReal_zero])
    exact ⟨0,⟨.zero,(cost_le .empty).trans zero_le_one⟩,by rw [smul_zero,hz]⟩
  · have hi := (inv_pos.mpr he).le
    exact ⟨(cost p T)⁻¹ • T,⟨h.smul hi,by rw [cost_scale _ h hi,inv_mul_cancel₀ he.ne']⟩,
      (smul_inv_smul₀ he.ne' T).symm⟩

def PaidOutputs (p : ℝ) (T : Op A B) (U : J → Op C D) : Prop :=
  (∑ j, cost p (U j) ≤ cost p T) ∧
    (Ball p T → ∃ q : J → ℝ, (∀ j, 0 ≤ q j) ∧ (∑ j, q j ≤ 1) ∧
      ∀ j, ∃ R, Ball p R ∧ U j = q j • R)

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem price_to_budget (hp : p ∈ Ioc (1:ℝ) 2) {U : J → Op C D}
    (hg : ∀ j, (U j).PosSemidef) (h : ∑ j, cost p (U j) ≤ cost p T) :
    PaidOutputs p T U :=
  ⟨h,fun hT => ⟨fun j => cost p (U j),fun j => cost_nn p (hg j),h.trans hT.2,
    fun j => budget hp (hg j)⟩⟩

theorem cp_price_left (hp : p ∈ Ioc (1:ℝ) 2) {Φ : J → Channel A C}
    (hop : Operation Φ) (h : T.PosSemidef) :
    PaidOutputs p T (fun j => actFirst (Φ j) T) := by
  obtain ⟨K,hK,hΦ⟩ := operation_kraus hop
  have he (j) : actFirst (Φ j) T = ∑ i, pushOp (leftAct (K (j,i))) T := by
    simp_rw [← left_lift]
    ext
    simp only [actFirst,of_apply,Matrix.sum_apply,hΦ]
  simp_rw [he]
  apply price_to_budget hp (fun _ => posSemidef_sum _ fun _ _ => push_psd _ h)
  have hk := cost_left hp hK h
  rw [Fintype.sum_prod_type (α₁ := J)] at hk
  apply le_trans _ hk
  exact Finset.sum_le_sum fun j _ => cost_sum p _ _ (fun _ => push_psd _ h)

theorem cp_price_right (hp : p ∈ Ioc (1:ℝ) 2) {Φ : J → Channel B D}
    (hop : Operation Φ) (h : T.PosSemidef) :
    PaidOutputs p T (fun j => amplify (Φ j) T) := by
  obtain ⟨K,hK,hΦ⟩ := operation_kraus hop
  have he (j) : amplify (Φ j) T = ∑ i, pushOp (rightAct (K (j,i))) T := by
    simp_rw [← right_lift]
    ext
    simp only [amplify,of_apply,Matrix.sum_apply,hΦ]
  simp_rw [he]
  apply price_to_budget hp (fun _ => posSemidef_sum _ fun _ _ => push_psd _ h)
  have hk := cost_right hp hK h
  rw [Fintype.sum_prod_type (α₁ := J)] at hk
  apply le_trans _ hk
  exact Finset.sum_le_sum fun j _ => cost_sum p _ _ (fun _ => push_psd _ h)

end Mregs
