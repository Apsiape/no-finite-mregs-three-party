import Mregs.Measurement

/-! Exact comparison with a spectator. The upper construction measures the
Bell projections and the complement. The reverse construction splits every
outcome into two compressed outcomes and rescales their assigned values.
Zero eigenvalues are allowed only off the support of the state. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {p r d e : ℝ} {σ : Obs A B}

def withRecord (d : ℝ) (σ : Obs A B) : Obs (Bool × A) (Bool × B) :=
  prob d 1 • σ.comp (clip 1) + prob d (-1) • σ.comp (clip (-1))

theorem prob_pos (hd : d ∈ Ioo (0:ℝ) 1) (he : e = 1 ∨ e = -1) : 0 < prob d e :=
  div_pos (sign_pos hd he) (by norm_num)

theorem probs (d : ℝ) : prob d 1 + prob d (-1) = 1 := by unfold prob; ring

theorem record_normal (hd : d ∈ Ioo (0:ℝ) 1) (hσ : Normal σ) : Normal (withRecord d σ) := by
  constructor
  · intro T h
    exact add_nonneg
      (mul_nonneg (prob_pos hd (.inl rfl)).le (hσ.pos _ (clip_psd 1 h)))
      (mul_nonneg (prob_pos hd (.inr rfl)).le (hσ.pos _ (clip_psd (-1) h)))
  · simp only [withRecord,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      clip_identity (show (1:ℝ) = 1 ∨ 1 = -1 from .inl rfl),
      clip_identity (show (-1:ℝ) = 1 ∨ -1 = -1 from .inr rfl),hσ.unit,smul_eq_mul,mul_one,probs]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem record_bell (d : ℝ) (σ : Obs A B) (T : Op A B) (he : e = 1 ∨ e = -1) :
    withRecord d σ (liftOp (bell e) T) = prob d e * σ T := by
  rcases he with rfl|rfl <;> norm_num [withRecord,clip_bell,map_smul]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem record_outside (d : ℝ) (σ : Obs A B) (T : Op A B) :
    withRecord d σ (liftOp outside T) = 0 := by simp [withRecord,clip_outside]

def upperTest (p : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (m : Measurement A B) :
    Measurement (Bool × A) (Bool × B) where
  I := Option (m.I ⊕ m.I)
  E i := i.elim (liftOp outside 1) (Sum.elim
    (fun j => liftOp (bell 1) (m.E j)) (fun j => liftOp (bell (-1)) (m.E j)))
  t i := i.elim 0 (Sum.elim
    (fun j => tau p r 1 * m.t j) (fun j => tau p r (-1) * m.t j))
  ps := by
    rintro (_|⟨j|j⟩)
    · exact grouped_psd outside_psd PosSemidef.one
    · exact grouped_psd (bell_psd 1) (m.ps j)
    · exact grouped_psd (bell_psd (-1)) (m.ps j)
  nn := by
    rintro (_|⟨j|j⟩)
    · exact le_rfl
    · exact mul_nonneg (tau_pos p hr (.inl rfl)).le (m.nn j)
    · exact mul_nonneg (tau_pos p hr (.inr rfl)).le (m.nn j)
  total := by
    simp only [Fintype.sum_option,Fintype.sum_sum_type,Option.elim_some,Option.elim_none,
      Sum.elim_inl,Sum.elim_inr,← map_sum,m.total]
    rw [add_comm,lift_complete]

theorem upper_candidate (p : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (m : Measurement A B) :
    candidate (upperTest p hr m) = grouped (comparison p r) (candidate m) := by
  unfold candidate
  erw [Fintype.sum_option (α := m.I ⊕ m.I)]
  simp only [upperTest,Fintype.sum_sum_type,Option.elim_some,
    Option.elim_none,Sum.elim_inl,Sum.elim_inr,zero_smul,zero_add,← lift_comparison,map_sum,
    map_smul,Finset.smul_sum,mul_smul]

theorem upper_allowed (hp : 1 ≤ p) (hr : r ∈ Ioo (0:ℝ) 1) {m : Measurement A B}
    (h : allowed p σ m) (d : ℝ) : allowed p (withRecord d σ) (upperTest p hr m) := by
  constructor
  · rw [upper_candidate]
    exact grouped_ball hp (comparison_ball hp hr) h.1
  · have hb (j : m.I) (e : ℝ) (he : e = 1 ∨ e = -1) (hz : tau p r e * m.t j = 0) :
        withRecord d σ (liftOp (bell e) (m.E j)) = 0 := by
      rw [record_bell d σ _ he,h.2 j ((mul_eq_zero.mp hz).resolve_left (tau_pos p hr he).ne'),mul_zero]
    rintro (_|⟨j|j⟩) hz
    · exact record_outside d σ _
    · exact hb j 1 (.inl rfl) hz
    · exact hb j (-1) (.inr rfl) hz

theorem score_factor {t x : ℝ} (ht : 0 < t) (hz : x = 0 → a = (0:ℝ)) :
    a * bits (t*x) = a * bits t + a * bits x := by
  by_cases hx : x = 0
  · simp [hz hx]
  rw [bits,bits,bits,Real.log_mul ht.ne' hx,add_div,mul_add]

theorem upper_score (hσ : Normal σ) (hr : r ∈ Ioo (0:ℝ) 1) {m : Measurement A B}
    (h : covers σ m) (d p : ℝ) :
    score (withRecord d σ) (upperTest p hr m) =
      score σ m + profile d p r := by
  have hs (e : ℝ) (he : e = 1 ∨ e = -1) :
      ∑ i, withRecord d σ (liftOp (bell e) (m.E i)) * bits (tau p r e * m.t i) =
        prob d e * (bits (tau p r e) - score σ m) := by
    simp only [record_bell d σ _ he,mul_assoc,score_factor (tau_pos p hr he) (h _),
      ← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,prob_total hσ m,one_mul,
      score,sub_neg_eq_add]
  unfold score
  erw [Fintype.sum_option (α := m.I ⊕ m.I)]
  simp only [upperTest,Fintype.sum_sum_type,Option.elim_some,
    Option.elim_none,Sum.elim_inl,Sum.elim_inr,record_outside,zero_mul,zero_add]
  rw [hs 1 (.inl rfl),hs (-1) (.inr rfl),← tau_profile d p hr]
  unfold score prob
  ring


def lowerTest (hd : d ∈ Ioo (0:ℝ) 1) (p : ℝ) (hr : r ∈ Ioo (0:ℝ) 1)
    (m : Measurement (Bool × A) (Bool × B)) : Measurement A B where
  I := m.I ⊕ m.I
  E := Sum.elim (fun i => prob d 1 • clip 1 (m.E i)) (fun i => prob d (-1) • clip (-1) (m.E i))
  t := Sum.elim (fun i => m.t i / tau p r 1) (fun i => m.t i / tau p r (-1))
  ps := by
    rintro (i|i)
    · exact (clip_psd 1 (m.ps i)).smul (prob_pos hd (.inl rfl)).le
    · exact (clip_psd (-1) (m.ps i)).smul (prob_pos hd (.inr rfl)).le
  nn := by
    rintro (i|i)
    · exact div_nonneg (m.nn i) (tau_pos p hr (.inl rfl)).le
    · exact div_nonneg (m.nn i) (tau_pos p hr (.inr rfl)).le
  total := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← Finset.smul_sum,
      ← map_sum,m.total,clip_identity (show (1:ℝ) = 1 ∨ 1 = -1 from .inl rfl),
      clip_identity (show (-1:ℝ) = 1 ∨ -1 = -1 from .inr rfl),← add_smul,probs,one_smul]

theorem lower_candidate (hd : d ∈ Ioo (0:ℝ) 1) (hp : 1 < p) (hr : r ∈ Ioo (0:ℝ) 1)
    (he : record p r = d) (m : Measurement (Bool × A) (Bool × B)) :
    candidate (lowerTest hd p hr m) = compress p r (candidate m) := by
  have heq (e : ℝ) (hs : e = 1 ∨ e = -1) (i : m.I) :
      m.t i / tau p r e * prob d e = witness p r e * m.t i := by
    have ht := tau_witness hp hr hs
    rw [he] at ht
    rw [← ht]
    have := tau_pos p hr hs
    field_simp
  unfold candidate
  erw [Fintype.sum_sum_type (α₁ := m.I) (α₂ := m.I)]
  simp only [lowerTest,Sum.elim_inl,Sum.elim_inr,compress,LinearMap.add_apply,LinearMap.smul_apply,
    map_sum,map_smul,smul_add,Finset.sum_add_distrib,smul_smul,mul_comm (m.t _) (witness _ _ _),
    heq 1 (.inl rfl),heq (-1) (.inr rfl)]

theorem branch_zero (hσ : Normal σ) (hd : d ∈ Ioo (0:ℝ) 1)
    {m : Measurement (Bool × A) (Bool × B)} (h : covers (withRecord d σ) m)
    {i : m.I} (hi : m.t i = 0) (he : e = 1 ∨ e = -1) :
    prob d e * σ (clip e (m.E i)) = 0 := by
  have hz : prob d 1 * σ (clip 1 (m.E i)) + prob d (-1) * σ (clip (-1) (m.E i)) = 0 := h i hi
  have hn (e : ℝ) (he : e = 1 ∨ e = -1) :=
    mul_nonneg (prob_pos hd he).le (hσ.pos _ (clip_psd e (m.ps i)))
  rcases he with rfl|rfl <;> linarith [hn 1 (.inl rfl),hn (-1) (.inr rfl)]

theorem lower_allowed (hσ : Normal σ) (hd : d ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioc (1:ℝ) 2)
    (hr : r ∈ Ioo (0:ℝ) 1) (he : record p r = d)
    {m : Measurement (Bool × A) (Bool × B)} (h : allowed p (withRecord d σ) m) :
    allowed p σ (lowerTest hd p hr m) := by
  constructor
  · rw [lower_candidate hd hp.1 hr he]
    exact compress_ball hp hr h.1
  · have hb (i : m.I) (e : ℝ) (hs : e = 1 ∨ e = -1) (hz : m.t i / tau p r e = 0) :
        σ (prob d e • clip e (m.E i)) = 0 := by
      rw [map_smul,smul_eq_mul]
      exact branch_zero hσ hd h.2 ((div_eq_zero_iff.mp hz).resolve_right (tau_pos p hr hs).ne') hs
    rintro (i|i)
    · exact hb i 1 (.inl rfl)
    · exact hb i (-1) (.inr rfl)


theorem lower_score (hσ : Normal σ) (hd : d ∈ Ioo (0:ℝ) 1) (p : ℝ)
    (hr : r ∈ Ioo (0:ℝ) 1) {m : Measurement (Bool × A) (Bool × B)}
    (h : covers (withRecord d σ) m) :
    score σ (lowerTest hd p hr m) = score (withRecord d σ) m - profile d p r := by
  have hs (e : ℝ) (he : e = 1 ∨ e = -1) :
      ∑ i, σ (prob d e • clip e (m.E i)) * bits (m.t i / tau p r e) =
      (∑ i, prob d e * σ (clip e (m.E i)) * bits (m.t i)) - prob d e * bits (tau p r e) := by
    have ha (i : m.I) : σ (prob d e • clip e (m.E i)) * bits (m.t i / tau p r e) =
        prob d e * σ (clip e (m.E i)) * bits (m.t i) -
          prob d e * σ (clip e (m.E i)) * bits (tau p r e) := by
      rw [map_smul,smul_eq_mul]
      by_cases hi : m.t i = 0
      · rw [branch_zero hσ hd h hi he]; ring
      · rw [bits,bits,bits,Real.log_div hi (tau_pos p hr he).ne',sub_div,mul_sub]
    simp only [ha,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,← map_sum,
      m.total,clip_identity he,hσ.unit,mul_one]
  unfold score
  erw [Fintype.sum_sum_type (α₁ := m.I) (α₂ := m.I)]
  simp only [lowerTest,Sum.elim_inl,Sum.elim_inr]
  rw [hs 1 (.inl rfl),hs (-1) (.inr rfl),← tau_profile d p hr]
  simp only [withRecord,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    smul_eq_mul,add_mul,Finset.sum_add_distrib]
  ring

/-- Exact spectator increment in the finite-measurement formulation. -/
theorem cross_increment (hσ : Normal σ) (hd : d ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioc (1:ℝ) 2) :
    cross p (withRecord d σ) = cross p σ + curve d p := by
  obtain ⟨hr,he⟩ := radius_spec hd hp.1
  apply le_antisymm
  · apply sub_le_iff_le_add.mp
    apply le_cross
    intro m hm
    have hh := cross_le hp (record_normal hd hσ) (upper_allowed hp.1.le hr hm d)
    rw [upper_score hσ hr hm.2] at hh
    exact sub_le_iff_le_add.mpr hh
  · apply le_cross
    intro m hm
    have hh := cross_le hp hσ (lower_allowed hσ hd hp hr he hm)
    rw [lower_score hσ hd p hr hm.2] at hh
    exact le_sub_iff_add_le.mp hh

end Mregs
