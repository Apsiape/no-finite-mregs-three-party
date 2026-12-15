import Mregs.Distance

/-! Moving spectral functions through a rectangular matrix. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {R T : Op A B} {S : Op C D} {p : ℝ}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem spectral_intertwine (U : Un I) (V : Un J) (x : I → ℝ) (y : J → ℝ)
    (M : Matrix I J ℂ) (h : spect U x * M = M * spect V y) (f : ℝ → ℝ) :
    spect U (f ∘ x) * M = M * spect V (f ∘ y) := by
  let W := star U.val * M * V.val
  have hW : diagonal (fun i => (x i : ℂ)) * W = W * diagonal (fun j => (y j : ℂ)) := by
    have he := congrArg (fun K => star U.val * K * V.val) h
    simp only [spect_eq,← Matrix.mul_assoc,Unitary.coe_star_mul_self,Matrix.one_mul] at he
    rw [Matrix.mul_assoc _ (star V.val),Unitary.coe_star_mul_self,Matrix.mul_one] at he
    simpa only [W,Matrix.mul_assoc] using he
  have hw : diagonal (fun i => (f (x i) : ℂ)) * W = W * diagonal (fun j => (f (y j) : ℂ)) := by
    ext i j
    have he := congrArg (fun K => K i j) hW
    simp only [diagonal_mul,mul_diagonal] at he ⊢
    by_cases hz : W i j = 0
    · simp [hz]
    rw [mul_comm (W i j)] at he
    rw [Complex.ofReal_inj.mp (mul_right_cancel₀ hz he),mul_comm]
  have hm : M = U.val * W * star V.val := by
    simp only [W,← Matrix.mul_assoc,U.property.2,Matrix.one_mul]
    rw [Matrix.mul_assoc,V.property.2,Matrix.mul_one]
  rw [spect_eq,spect_eq,hm]
  simp only [Function.comp_apply,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (star U.val) U.val,Unitary.coe_star_mul_self,Matrix.mul_one,
    Matrix.mul_assoc _ (star V.val) V.val,Unitary.coe_star_mul_self,Matrix.mul_one,
    Matrix.mul_assoc U.val (diagonal _) W,hw,← Matrix.mul_assoc]

theorem entropy_trace (s : Spectrum A B) (h : State (density s)) :
    entropy (expect (density s)) = -(density s * spect s.U (bits ∘ s.r)).trace.re := by
  rw [entropy_formula h,density,spect_mul,spect_trace]
  rfl

theorem entropy_sides (M : Matrix (A × B) (C × D) ℂ) (h : State (M * Mᴴ)) :
    entropy (expect (M*Mᴴ)) = entropy (expect (Mᴴ*M)) := by
  have g : State (Mᴴ*M) := ⟨posSemidef_conjTranspose_mul_self _,by rw [trace_mul_comm]; exact h.tr⟩
  obtain ⟨s,hs⟩ := spectrum_exists h.ps
  obtain ⟨t,ht⟩ := spectrum_exists g.ps
  have he : density s * M = M * density t := by rw [← hs,← ht,Matrix.mul_assoc]
  have hg := spectral_intertwine _ _ _ _ M he bits
  rw [hs,ht,entropy_trace s (hs ▸ h),entropy_trace t (ht ▸ g),← hs,← ht,trace_mul_cycle,
    hg,trace_mul_comm _ Mᴴ,← Matrix.mul_assoc]

def wide (ψ : Triple A B C) : Matrix (A × B) (C × Unit) ℂ := .of fun i j => ψ i j.1
def other (ψ : Triple A B C) := (wide ψ)ᴴ * wide ψ

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype A] [Fintype B] in
theorem wide_reduced (ψ : Triple A B C) : wide ψ * (wide ψ)ᴴ = reduced ψ := by
  ext; simp [wide,reduced,mul_apply,Fintype.sum_prod_type]

theorem other_entropy {ψ : Triple A B C} (h : unitVec ψ) :
    entropy (expect (reduced ψ)) = entropy (expect (other ψ)) := by
  rw [← wide_reduced]
  exact entropy_sides _ (by rw [wide_reduced]; exact pure_state h)

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem other_state {ψ : Triple A B C} (h : unitVec ψ) : State (other ψ) := by
  refine ⟨posSemidef_conjTranspose_mul_self _,?_⟩
  rw [other,trace_mul_comm,wide_reduced]
  exact h


omit [DecidableEq I] in
theorem expect_sum (R : I → Op A B) (w : I → ℝ) :
    expect (∑ i, w i • R i) = ∑ i, w i • expect (R i) := by
  ext T
  simp only [expect,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,
    Finset.sum_mul,smul_mul_assoc,trace_sum,Complex.re_sum,trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul,smul_eq_mul]

omit [DecidableEq I] in
theorem marginal_concave (hp : p ∈ Ioc (1:ℝ) 2) {W : I → Op A B} (hW : ∀ i, State (W i))
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h : State R) (he : ∑ i, w i • W i = R) :
    ∑ i, w i * marginal p (expect (W i)) ≤ marginal p (expect R) := by
  rw [marginal_cross hp (state_normal h)]
  apply le_cross
  intro m hm
  have hh : expect R = ∑ i, w i • expect (W i) := by rw [← expect_sum,he]
  have hs : score (expect R) m = ∑ i, w i * score (expect (W i)) m := by
    rw [hh]
    simp only [score,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.sum_mul,
      Finset.mul_sum,mul_neg,Finset.sum_neg_distrib,mul_assoc]
    rw [Finset.sum_comm]
  rw [hs]
  apply Finset.sum_le_sum
  intro i _
  rcases (hw i).eq_or_lt with hv|hv
  · simp [← hv]
  rw [marginal_cross hp (state_normal (hW i))]
  apply mul_le_mul_of_nonneg_left _ hv.le
  apply cross_le hp (state_normal (hW i)) (m := m)
  refine ⟨hm.1,?_⟩
  intro j hj
  have hz := hm.2 j hj
  rw [hh] at hz
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at hz
  have hn (k) (_ : k ∈ Finset.univ) :=
    mul_nonneg (hw k) ((state_normal (hW k)).pos _ (m.ps j))
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hz i
    (Finset.mem_univ i))).resolve_left hv.ne'

omit [DecidableEq I] in
theorem entropy_concave {W : I → Op A B} (hW : ∀ i, State (W i)) {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : State R) (he : ∑ i, w i • W i = R) :
    ∑ i, w i * entropy (expect (W i)) ≤ entropy (expect R) := by
  have hh := marginal_concave (p := 2) (by constructor <;> norm_num) hW hw h he
  simpa only [marginal_eq,entropy,show (1:ℝ)+1 = 2 by norm_num] using hh

end Mregs
