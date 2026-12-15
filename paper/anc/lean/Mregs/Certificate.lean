import Mregs.Profile

/-! Scalar supporting form of Lemma 4.2. The ratio comparison below uses only
real powers. It is equivalent to the hyperbolic inequality on page 10. -/
noncomputable section
open Set Real
namespace Mregs


variable {q p r s t d : ℝ}

/-- Algebraic form of sinh(q u) ≤ q sinh u, with s = exp(-u). -/
theorem reciprocal_gap (hq : q ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (s^q)⁻¹ - s^q ≤ q * (s⁻¹ - s) := by
  let f (x : ℝ) := ((x^q)⁻¹ - x^q) - q * (x⁻¹ - x)
  have hh : f s ≤ f 1 := by
    apply compare_primitive hs.2.le
    intro x hx
    have hx0 := hs.1.trans_le hx.1
    have hxq : 0 < x^q := by positivity
    have hid := hasDerivAt_id' x
    have hd := hid.rpow_const (p := q) (.inl hx0.ne')
    refine ⟨_, ((hd.inv hxq.ne').sub hd).sub
      (((hid.inv hx0.ne').sub hid).const_mul q), ?_⟩
    intro hi
    have hx1 := hi.2
    have hb := Real.rpow_lt_one hx0.le hx1 hq.1
    have ha : x ≤ x^q := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le hq.2
    have hc : x * x^q < 1 := (mul_le_of_le_one_right hx0.le hb.le).trans_lt hx1
    have hz := mul_nonneg (mul_nonneg hq.1.le (sub_nonneg.mpr ha)) (sub_nonneg.mpr hc.le)
    rw [Real.rpow_sub_one hx0.ne']
    field_simp
    linarith only [hz]
  simpa [f,sub_nonpos] using hh

theorem slope_mono (hp : p ∈ Ioc (1 : ℝ) 2) : MonotoneOn (slope p) (Ioo 0 1) := by
  intro s hs t ht hst
  apply compare_primitive hst
  intro x hx
  have hx0 := hs.1.trans_le hx.1
  have hx1 := hx.2.trans_lt ht.2
  have h0 := hp.1
  have h1 : 0 < p := by linarith
  have hq : p-1 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith,by linarith [hp.2]⟩
  have hxq : 0 < x ^ (p-1) := by positivity
  have hden := sub_pos.mpr (Real.rpow_lt_one hx0.le hx1 h1)
  have hid := hasDerivAt_id' x
  refine ⟨_, ((hid.rpow_const (p := p-1) (.inl hx0.ne')).sub hid).div
    ((hid.rpow_const (p := p) (.inr h0.le)).const_sub 1) hden.ne', ?_⟩
  intro _
  apply div_nonneg _ (sq_nonneg _)
  simp only [Pi.sub_apply]
  rw [Real.rpow_sub_one hx0.ne' (p-1), power_step hx0.le h0]
  have he := mul_le_mul_of_nonneg_left (reciprocal_gap hq ⟨hx0,hx1⟩) hxq.le
  field_simp at he ⊢
  linarith only [he]


theorem coeff_pos (p : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < coeff p r := by
  have := hr.1
  unfold coeff
  positivity

theorem diag_pos (hp : 1 < p) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < diagH p r := by
  exact div_pos (mul_pos (coeff_pos p hr) (sub_pos.mpr
    (Real.rpow_lt_one hr.1.le hr.2 (by linarith)))) (by nlinarith [hr.1,hr.2])

theorem off_pos (hp : p ∈ Ioo (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < offH p r := by
  have hh : r < r ^ (p-1) := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt hr.1 hr.2
      (show p - 1 < 1 by linarith [hp.2])
  exact div_pos (mul_pos (coeff_pos p hr) (sub_pos.mpr hh)) (by nlinarith [hr.1,hr.2])

theorem off_nn (hp : p ∈ Ioc (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 ≤ offH p r := by
  rcases hp.2.eq_or_lt with h|h
  · rw [h,offH,show (2:ℝ)-1=1 by norm_num,Real.rpow_one,sub_self,mul_zero,zero_div]
  · exact (off_pos ⟨hp.1,h⟩ hr).le

theorem slope_at (hp : 1 < p) (hr : r ∈ Ioo (0 : ℝ) 1) :
    diagH p r * slope p r = offH p r := by
  have hn := sub_pos.mpr (Real.rpow_lt_one hr.1.le hr.2 (show 0 < p by linarith))
  unfold diagH offH slope
  field_simp

theorem objective_deriv (hp : 1 < p) (r : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (objective p r)
      (2 * (offH p r * (1 - s^p) - diagH p r * (s^(p-1)-s)) /
        ((1 + s^p) * (1 + s^p) ^ (2/p))) s := by
  let a := diagH p r
  let b := offH p r
  have hid := hasDerivAt_id' s
  have h0 : 0 < p := by linarith
  have hden : 0 < 1 + s^p := by positivity
  have hnum : HasDerivAt (fun x => form p r 1 x) (2*a*s + 2*b) s := by
    exact ((((hid.pow 2).const_add (1^2)).const_mul a).add
      (hid.const_mul (2*b*1))).congr_deriv (by norm_num; ring)
  have ht := ((hid.rpow_const (p := p) (.inr hp.le)).const_add 1).rpow_const
    (p := 2/p) (.inl hden.ne')
  apply (hnum.div ht (by dsimp; positivity)).congr_deriv
  dsimp only [a,b,form]
  rw [Real.rpow_sub_one hden.ne',power_step hs hp]
  field_simp
  ring

theorem objective_peak (hp : p ∈ Ioc (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : objective p r s ≤ objective p r r := by
  have h0 : 0 < p := by linarith [hp.1]
  have ha := diag_pos hp.1 hr
  rcases le_total s r with h|h
  · apply compare_primitive h
    intro x hx
    have hx0 := hs.1.trans hx.1
    refine ⟨_,objective_deriv hp.1 r hx0,fun hi => ?_⟩
    have hx1 := hx.2.trans_lt hr.2
    have hden := sub_pos.mpr (Real.rpow_lt_one hx0 hx1 h0)
    have hh := mul_le_mul_of_nonneg_left
      (slope_mono hp ⟨hs.1.trans_lt hi.1,hx1⟩ hr hx.2) ha.le
    rw [slope_at hp.1 hr,slope,← mul_div_assoc,div_le_iff₀ hden] at hh
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hh)) (by positivity)
  · apply neg_le_neg_iff.mp
    change (-objective p r) r ≤ (-objective p r) s
    apply compare_primitive (f := -objective p r) h
    intro x hx
    have hx0 := hr.1.trans_le hx.1
    refine ⟨_,(objective_deriv hp.1 r hx0.le).neg,fun hi => neg_nonneg.mpr ?_⟩
    have hx1 := hi.2.trans_le hs.2
    have hden := sub_pos.mpr (Real.rpow_lt_one hx0.le hx1 h0)
    have hh := mul_le_mul_of_nonneg_left (slope_mono hp hr ⟨hx0,hx1⟩ hx.1) ha.le
    rw [slope_at hp.1 hr,slope,← mul_div_assoc,le_div_iff₀ hden] at hh
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num) (sub_nonpos.mpr hh)) (by positivity)

theorem objective_one (hp : 1 < p) (hr : r ∈ Ioo (0 : ℝ) 1) : objective p r r = 1 := by
  have h0 := hr.1
  have hn : 0 < 1-r^2 := by nlinarith [hr.2]
  have ht : 0 < 1+r^p := by positivity
  rw [objective, div_eq_iff (by positivity),one_mul]
  unfold form diagH offH coeff
  rw [Real.rpow_sub_one ht.ne',power_step h0.le hp]
  field_simp
  ring


theorem form_ordered (hp : p ∈ Ioc (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1)
    {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    form p r x y ≤ (x^p + y^p) ^ (2/p) := by
  have hp0 : 0 < p := by linarith [hp.1]
  rcases (hy.trans hxy).eq_or_lt with hx|hx
  · have hy0 := le_antisymm (hxy.trans hx.ge) hy
    rw [← hx,hy0]
    simp only [form,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,mul_zero]
    positivity
  have hs : y / x ∈ Icc (0 : ℝ) 1 := ⟨by positivity,(div_le_one hx).mpr hxy⟩
  have hh := objective_peak hp hr hs
  rw [objective_one hp.1 hr,objective,div_le_one (by positivity)] at hh
  have hx2 : (x^p) ^ (2/p) = x^2 := by
    rw [← Real.rpow_mul hx.le, mul_div_cancel₀ _ hp0.ne',Real.rpow_two]
  have hform : form p r x y = x^2 * form p r 1 (y/x) := by
    unfold form
    field_simp
  rw [hform]
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg x)).trans
  apply le_of_eq
  rw [← hx2, ← Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hy hx.le,
    mul_add, mul_one, mul_div_cancel₀ _ (by positivity : x^p ≠ 0)]

theorem form_bound (hp : p ∈ Ioc (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    form p r x y ≤ (x^p + y^p) ^ (2/p) := by
  rcases le_total y x with h|h
  · exact form_ordered hp hr hy h
  rw [show form p r x y = form p r y x by unfold form; ring,add_comm (x^p)]
  exact form_ordered hp hr hx h


variable {e : ℝ}

theorem sign_pos (hr : r ∈ Ioo (0 : ℝ) 1) (he : e = 1 ∨ e = -1) : 0 < 1 + e*r := by
  rcases he with rfl|rfl <;> linarith [hr.1,hr.2]

theorem tau_pos (p : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (he : e = 1 ∨ e = -1) :
    0 < tau p r e := by
  have h0 := hr.1
  have h1 := sign_pos hr he
  unfold tau
  positivity

theorem witness_pos (hp : 1 < p) (hr : r ∈ Ioo (0 : ℝ) 1) (he : e = 1 ∨ e = -1) :
    0 < witness p r e := by
  have h0 := hr.1
  have hq : r^(p-1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity,Real.rpow_lt_one h0.le hr.2 (sub_pos.mpr hp)⟩
  exact div_pos (mul_pos (coeff_pos p hr) (sign_pos hq he)) (sign_pos hr he)

theorem tau_witness (hp : 1 < p) (hr : r ∈ Ioo (0 : ℝ) 1) (he : e = 1 ∨ e = -1) :
    tau p r e * witness p r e = prob (record p r) e := by
  have h0 := hr.1
  have h1 := sign_pos hr he
  have h2 : 0 < 1 + r^p := by positivity
  unfold tau witness coeff prob record
  rw [Real.rpow_sub_one h2.ne']
  field_simp
  rw [power_step h0.le hp]
  rcases he with rfl|rfl <;> ring

theorem eigenvalues (hp : 1 < p) (hr : r ∈ Ioo (0 : ℝ) 1) (he : e = 1 ∨ e = -1) :
    diagH p r + e * offH p r = witness p r e := by
  have h0 := hr.1
  have hn : 0 < 1-r^2 := by nlinarith [hr.2]
  have h1 := sign_pos hr he
  unfold diagH offH witness
  rw [eq_div_iff h1.ne',power_step h0.le hp]
  field_simp
  rcases he with rfl|rfl <;> ring

/-- Equation (14) in Bell coordinates. -/
theorem complex_support (hp : p ∈ Ioc (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1) (z w : ℂ) :
    witness p r 1 / 2 * ‖z+w‖^2 + witness p r (-1) / 2 * ‖z-w‖^2
      ≤ (‖z‖^p + ‖w‖^p) ^ (2/p) := by
  apply le_trans _ (form_bound hp hr (norm_nonneg z) (norm_nonneg w))
  rw [← eigenvalues hp.1 hr (.inl rfl),← eigenvalues hp.1 hr (.inr rfl),
    Complex.sq_norm,Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  have hh := Complex.re_le_norm (z * (starRingEnd ℂ) w)
  rw [Complex.norm_mul,Complex.norm_conj] at hh
  unfold form
  linarith only [mul_le_mul_of_nonneg_left hh (off_nn hp hr)]


theorem tau_profile (d p : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    -prob d 1 * bits (tau p r 1) - prob d (-1) * bits (tau p r (-1)) = profile d p r := by
  have h0 := hr.1
  have h1 : 0 < 1 - r := by linarith [hr.2]
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold prob bits tau profile
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg]
  rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_rpow (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  simp only [div_eq_mul_inv]
  field_simp
  ring

theorem entropy_shift (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    bellEntropy d + shift d p (radius d p) = curve d p := by
  obtain ⟨hr,he⟩ := radius_spec hd hp
  have hh (e : ℝ) (hs : e = 1 ∨ e = -1) :
      bits (prob d e) = bits (tau p (radius d p) e) + bits (witness p (radius d p) e) := by
    have hv := tau_witness hp hr hs
    rw [he] at hv
    unfold bits
    rw [← hv,Real.log_mul (tau_pos p hr hs).ne' (witness_pos hp hr hs).ne',add_div]
  rw [curve,← tau_profile d p hr,bellEntropy,hh 1 (.inl rfl),hh (-1) (.inr rfl),shift]
  ring

end Mregs
