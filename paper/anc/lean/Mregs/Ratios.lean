import Mregs.Mixing

/-! Resolvent comparison for the relative modular operator in finite dimensions.
The tests below carry spectral ratios. They need no inverse on a null space. -/
noncomputable section
open Matrix Real Set Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {m n : Measurement A B} {ρ : Obs A B}

omit [Fintype A] [Fintype B] in
theorem score_of_resolv (hρ : Normal ρ) (hm : covers ρ m)
    (h : ∀ a : ℝ, 0 < a → ρ (resolv n a) ≤ ρ (resolv m a)) :
    covers ρ n ∧ score ρ n ≤ score ρ m := by
  have hz : covers ρ n := by
    intro i hi
    apply le_antisymm _ (hρ.pos _ (n.ps i))
    apply ge_of_tendsto (zero_residue hm)
    filter_upwards [eventually_mem_nhdsWithin] with a ha
    change 0 < a at ha
    apply le_trans _ (mul_le_mul_of_nonneg_left (h a ha) ha.le)
    rw [resolv,map_sum,Finset.mul_sum]
    apply le_trans _ (Finset.single_le_sum (f := fun j => a * ρ ((n.t j + a)⁻¹ • n.E j))
      (fun j _ => mul_nonneg ha.le (hρ.pos _ ((n.ps j).smul
        (inv_nonneg.mpr (add_nonneg (n.nn j) ha.le))))) (Finset.mem_univ i))
    rw [hi,zero_add,map_smul,smul_eq_mul,mul_inv_cancel_left₀ ha.ne']
  refine ⟨hz,?_⟩
  have htop : Tendsto (fun a => logMean ρ m a - logMean ρ n a) atTop (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_right,sub_self] using (log_infty hρ m).sub (log_infty hρ n)
  have he : logMean ρ m 0 ≤ logMean ρ n 0 := by
    apply le_of_tendsto_of_tendsto (log_zero hm) (log_zero hz)
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    change 0 < x at hx
    apply sub_nonpos.mp
    apply ge_of_tendsto htop
    filter_upwards [eventually_ge_atTop x] with y hy
    apply compare_primitive (f := logMean ρ m - logMean ρ n) hy
    intro t ht
    have ht0 := hx.trans_le ht.1
    exact ⟨_,(log_deriv ρ m ht0).sub (log_deriv ρ n ht0),
      fun _ => sub_nonneg.mpr (h t ht0)⟩
  simp only [score,bits,← mul_div_assoc,← Finset.sum_div]
  simp only [logMean,add_zero] at he
  exact neg_le_neg (div_le_div_of_nonneg_right he (Real.log_nonneg (by norm_num)))

structure Spectrum (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] where
  U : Un (A × B)
  r : A × B → ℝ
  nn : ∀ i, 0 ≤ r i

variable (s : Spectrum A B)

def density := spect s.U s.r

theorem density_ps : (density s).PosSemidef :=
  posSemidef_sum _ fun i _ => (proj_psd s.U i).smul (s.nn i)

theorem spectrum_exists {R : Op A B} (hR : R.PosSemidef) : ∃ u : Spectrum A B, R = density u := by
  obtain ⟨U,r,h,hr⟩ := resolution hR
  exact ⟨⟨U,r,h⟩,hr⟩

def ratioTest (n : Measurement A B) : Measurement A B where
  I := (A × B) × n.I
  E i := expect (proj s.U i.1) (n.E i.2) • proj s.U i.1
  t i := n.t i.2 / s.r i.1
  ps i := (proj_psd _ _).smul ((proj_normal _ _).pos _ (n.ps _))
  nn i := div_nonneg (n.nn _) (s.nn _)
  total := by
    simp only [Fintype.sum_prod_type,← Finset.sum_smul,prob_total (proj_normal _ _),one_smul,proj_sum]

theorem ratio_prob (n : Measurement A B) (i : A × B) (j : n.I) :
    expect (density s) ((ratioTest s n).E (i,j)) =
      s.r i * expect (proj s.U i) (n.E j) := by
  change expect (spect _ _) (_ • proj _ _) = _
  rw [map_smul,smul_eq_mul,spect_probs,mul_comm]

theorem ratio_covers : covers (expect (density s)) (ratioTest s n) ↔ covers (expect (density s)) n := by
  constructor
  · intro h j hj
    rw [density,expect_spect]
    apply Finset.sum_eq_zero
    intro i _
    rw [← ratio_prob]
    exact h (i,j) (by change n.t j / s.r i = 0; rw [hj,zero_div])
  · rintro h ⟨i,j⟩ hi
    rw [ratio_prob]
    by_cases hr : s.r i = 0
    · rw [hr,zero_mul]
    have hj : n.t j = 0 := (div_eq_zero_iff.mp hi).resolve_right hr
    have ht (k) (_ : k ∈ Finset.univ) := mul_nonneg (s.nn k) ((proj_normal s.U k).pos _ (n.ps j))
    apply le_antisymm _ (ht i (Finset.mem_univ i))
    apply le_trans (Finset.single_le_sum ht (Finset.mem_univ i))
    rw [← expect_spect]
    exact (h j hj).le

theorem ratio_score (h : covers (expect (density s)) n) :
    score (expect (density s)) (ratioTest s n) = score (expect (density s)) n - shannon s.r := by
  let w (i : A × B) (j : n.I) := expect (proj s.U i) (n.E j)
  have ht (i j) : expect (density s) ((ratioTest s n).E (i,j)) *
      bits ((ratioTest s n).t (i,j)) = s.r i*w i j * bits (n.t j) - s.r i * bits (s.r i) * w i j := by
    have hh := (ratio_covers s).mpr h
    rw [ratio_prob]
    change s.r i * w i j * bits (n.t j / s.r i) = _
    by_cases hr : s.r i = 0
    · simp [hr]
    by_cases hj : n.t j = 0
    · have he := hh (i,j) (by change n.t j / s.r i = 0; rw [hj,zero_div])
      rw [ratio_prob] at he
      simp [w,(mul_eq_zero.mp he).resolve_left hr]
    rw [bits,bits,bits,Real.log_div hj hr]
    ring
  unfold score
  erw [Fintype.sum_prod_type (α₁ := A × B) (α₂ := n.I)]
  simp only [ht,Finset.sum_sub_distrib,← Finset.mul_sum,show ∀ i, ∑ j, w i j = 1 from
    fun i => prob_total (proj_normal _ _) n,mul_one]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,w,← expect_spect,density,shannon]
  ring


theorem density_proj (i : A × B) : density s * proj s.U i = s.r i • proj s.U i := by
  rw [density,spect,Finset.sum_mul,Finset.sum_eq_single i]
  · have he : corr (s.U.val.col i) (s.U.val.col i) = (star s.U.val * s.U.val) i i := rfl
    rw [Unitary.coe_star_mul_self,one_apply,ite_eq_left rfl] at he
    rw [smul_mul_assoc,proj,vecMulVec_mul_vecMulVec,← corr,he,one_smul]
  · intro j _ hj
    rw [smul_mul_assoc,proj,proj,vecMulVec_mul_vecMulVec,← corr,(frame_unitary s.U).orth _ _ hj,
      zero_smul,vecMulVec_zero,smul_zero]
  · simp

def optimizer (n : Measurement A B) (a : ℝ) : Op A B :=
  ∑ i, s.r i • (proj s.U i * resolv n (a*s.r i))

theorem solve_equation {a : ℝ} (ha : 0 < a) (hn : Sharp n) :
    optimizer s n a * candidate n + a • (density s * optimizer s n a) = density s := by
  rw [optimizer,Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  change _ = ∑ i, s.r i • proj s.U i
  apply Finset.sum_congr rfl
  intro i _
  rcases (s.nn i).eq_or_lt with he|hr
  · simp [← he]
  have hh := congrArg (fun x => s.r i • (proj s.U i * x))
    (sharp_resolv hn (mul_pos ha hr)).2
  simp only [mul_add,mul_smul_comm,mul_one,smul_add,← mul_assoc] at hh
  rw [smul_mul_assoc,mul_smul_comm,← mul_assoc (density s),density_proj,smul_mul_assoc]
  rw [← hh]
  simp only [smul_smul,mul_assoc,mul_left_comm]

theorem optimize_value (n : Measurement A B) (a : ℝ) :
    expect (density s) (resolv (ratioTest s n) a) = expect (density s) (optimizer s n a) := by
  rw [resolv,map_sum,optimizer,map_sum]
  erw [Fintype.sum_prod_type (α₁ := A × B) (α₂ := n.I)]
  apply Finset.sum_congr rfl
  intro i _
  have he (R : Op A B) : expect (density s) (proj s.U i * R) = s.r i * expect (proj s.U i) R := by
    change (density s * (proj _ _ * R)).trace.re = _
    rw [← mul_assoc,density_proj,smul_mul_assoc,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    rfl
  rw [map_smul,smul_eq_mul,he,resolv,map_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,ratio_prob,map_smul,smul_eq_mul]
  change (n.t j / s.r i + a)⁻¹ * _ = _
  by_cases hz : s.r i = 0
  · simp [hz]
  rw [div_add' _ _ _ hz,inv_div,div_eq_mul_inv]
  ring

end Mregs
