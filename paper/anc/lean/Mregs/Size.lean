import Mregs.Discard

/-! Product states and the dimension bound. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {R T : Op A B} {S : Op C D} {p : ℝ}

omit [DecidableEq A] [DecidableEq B] in
theorem product_price (hp : 1 ≤ p) {x : A → ℂ} {y : B → ℂ} (hx : corr x x = 1)
    (hy : corr y y = 1) : Ball p (ket (vecMulVec x (star y))) := by
  have hx' : Frame (fun _ : Unit => x) := ⟨fun i j h => (h (Subsingleton.elim i j)).elim,
    fun _ => Or.inr hx⟩
  have hy' : Frame (fun _ : Unit => y) := ⟨fun i j h => (h (Subsingleton.elim i j)).elim,
    fun _ => Or.inr hy⟩
  have he : Expansion (vecMulVec x (star y)) (fun _ : Unit => 1)
      (fun _ => x) (fun _ => y) := by
    refine ⟨fun _ => zero_le_one,hx',hy',?_,?_⟩
    · intro i
      rw [amplitude,vecMulVec_mulVec,← corr,hy,MulOpposite.op_one,one_smul,hx,Complex.ofReal_one]
    · intro z
      simp [vecMulVec_mulVec,corr]
  refine ⟨paid_psd (.pure (p := p) _),(cost_le (.pure _)).trans ?_⟩
  simp [sch,mass_expansion hp he]

omit [DecidableEq A] [DecidableEq B] in
theorem ket_ps (M : Matrix A B ℂ) : (ket M).PosSemidef :=
  posSemidef_vecMulVec_self_star _

omit [DecidableEq A] [DecidableEq B] in
theorem separable_price (hp : 1 ≤ p) {I : Type} [Fintype I] {x : I → A → ℂ}
    {y : I → B → ℂ} (hx : ∀ i, corr (x i) (x i) = 1) (hy : ∀ i, corr (y i) (y i) = 1)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    Ball p (∑ i, w i • ket (vecMulVec (x i) (star (y i)))) := by
  refine ⟨posSemidef_sum _ fun i _ => (ket_ps _).smul (hw i),?_⟩
  apply (cost_sum p _ _ (fun i => (ket_ps _).smul (hw i))).trans
  apply le_trans _ ht.le
  exact Finset.sum_le_sum fun i _ => by
    rw [cost_scale p (ket_ps _) (hw i)]
    exact mul_le_of_le_one_right (hw i) (product_price hp (hx i) (hy i)).2

theorem price_identity (hp : 1 ≤ p) : cost p (1 : Op A B) ≤ (Fintype.card (A × B) : ℝ) := by
  have hh (i : A × B) : Ball p (proj (1 : Un (A × B)) i) := by
    have he : proj (1 : Un (A × B)) i = ket (vecMulVec (key i.1) (star (key i.2))) := by
      have ht : (1 : Matrix (A × B) (A × B) ℂ).col i =
          vec (vecMulVec (key i.1) (star (key i.2))) := by
        funext j
        rcases j with ⟨a,b⟩; rcases i with ⟨c,d⟩
        simp [vec,key,Pi.single_apply,one_apply,ite_and,vecMulVec_apply]
        split_ifs <;> rfl
      exact congrArg (fun x => vecMulVec x (star x)) ht
    rw [he]
    apply product_price hp <;> simp [key,corr,dotProduct_single]
  rw [← proj_sum (1 : Un (A × B))]
  apply (cost_sum p _ _ (proj_psd _)).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (hh i).2

theorem size_pos (h : State R) : 0 < (Fintype.card (A × B) : ℝ) := by
  have ht := expect_bound (state_normal h) (PosSemidef.one (n := A × B) (R := ℂ))
  rw [(state_normal h).unit,trace_one] at ht
  norm_num at ht
  exact lt_of_lt_of_le zero_lt_one (by simpa using ht)

theorem marginal_bound (hp : p ∈ Ioc (1:ℝ) 2) (h : State R) :
    marginal p (expect R) ≤ bits (Fintype.card (A × B)) := by
  let k : ℝ := Fintype.card (A × B)
  have hk : 0 < k := size_pos h
  let m : Measurement A B := ⟨Unit,fun _ => 1,fun _ => k⁻¹,fun _ => .one,
    fun _ => (inv_pos.mpr hk).le,by simp⟩
  have hm : allowed p (expect R) m := by
    refine ⟨?_,fun _ he => False.elim ((inv_pos.mpr hk).ne' he)⟩
    have ht : candidate m = k⁻¹ • (1 : Op A B) := by simp [candidate,m]
    rw [ht]
    refine ⟨PosSemidef.one.smul (inv_pos.mpr hk).le,?_⟩
    rw [cost_scale p .one (inv_pos.mpr hk).le]
    exact (mul_le_mul_of_nonneg_left (price_identity hp.1.le) (inv_pos.mpr hk).le).trans
      (inv_mul_cancel₀ hk.ne').le
  rw [marginal_cross hp (state_normal h)]
  apply (cross_le hp (state_normal h) hm).trans_eq
  change -(∑ _ : Unit, expect R 1 * bits k⁻¹) = bits k
  simp [(state_normal h).unit,bits,Real.log_inv,neg_div]

theorem entropy_nonneg (h : State R) : 0 ≤ entropy (expect R) := by
  have hp : (2:ℝ) ∈ Ioc (1:ℝ) 2 := ⟨by norm_num,le_rfl⟩
  rw [entropy,show (1:ℝ)+1 = 2 by norm_num,spectral_reduction (state_normal h) hp]
  exact cross_nn hp (state_normal h)

theorem entropy_le_marginal (hp : p ∈ Ioc (1:ℝ) 2) (h : State R) :
    entropy (expect R) ≤ marginal p (expect R) := by
  rw [marginal_cross hp (state_normal h),entropy,show (1:ℝ)+1 = 2 by norm_num,
    spectral_reduction (state_normal h) (by constructor <;> norm_num)]
  apply le_cross
  intro m hm
  refine cross_le (p := 2) (by constructor <;> norm_num) (state_normal h) (m := m) ⟨⟨hm.1.1,?_⟩,hm.2⟩
  rw [cost_two hm.1.1]
  exact (cost_trace hp hm.1.1).trans hm.1.2

theorem feasible_value (hp : p ∈ Ioc (1:ℝ) 2) (h : State R) (hR : Ball p R) :
    marginal p (expect R) = entropy (expect R) := by
  apply le_antisymm _ (entropy_le_marginal hp h)
  obtain ⟨s,rfl⟩ := spectrum_exists h.ps
  rw [entropy_formula h,marginal_cross hp (state_normal h)]
  have hc : covers (expect (density s)) (spectralTest s.U s.r s.nn) :=
    fun i hi => (spect_probs _ _ i).trans hi
  apply (cross_le hp (state_normal h) (m := spectralTest s.U s.r s.nn) ⟨hR,hc⟩).trans_eq
  change -(∑ i, expect (spect s.U s.r) (proj s.U i) * bits (s.r i)) = _
  simp only [spect_probs,shannon]

end Mregs
