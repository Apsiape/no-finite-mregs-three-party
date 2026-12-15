import Mregs.Foundation

/-! Equations (12), (17) and (18). Compare primitives on the closed intervals
by their derivatives on the interior. This avoids differentiating a negative
power at zero. -/
noncomputable section
open Real Set Filter Topology
namespace Mregs

def record (p s : ℝ) : ℝ := (s + s ^ (p - 1)) / (1 + s ^ p)

def profile (d p s : ℝ) : ℝ :=
  1 + 2 / p * (log (1 + s ^ p) / log 2) -
    (1 + d) * (log (1 + s) / log 2) - (1 - d) * (log (1 - s) / log 2)

def gain (d p s : ℝ) : ℝ :=
  (1+d)/2 * log (1+s) + (1-d)/2 * log (1-s) - log (1+s^p)/p

def cutoff (d p : ℝ) : ℝ := d ^ (1 / (p - 1))
def area (d p : ℝ) : ℝ := (p - 1) * d * cutoff d p / p

variable {d p s t : ℝ}

theorem power_step (hs : 0 ≤ s) (hp : 1 < p) : s ^ p = s * s ^ (p-1) := by
  rcases hs.eq_or_lt with rfl|h
  · rw [Real.zero_rpow (by linarith : p ≠ 0), zero_mul]
  · rw [Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne']

theorem record_strict (hp : 1 < p) : StrictMonoOn (record p) (Ioo 0 1) := by
  intro s hs t ht hst
  have h₁ := hs.1
  have h₂ := ht.1
  have hq := sub_pos.mpr hp
  have ha := Real.rpow_lt_one h₁.le hs.2 hq
  have hb := Real.rpow_lt_one h₂.le ht.2 hq
  have hh := Real.rpow_lt_rpow h₁.le hst hq
  have he := mul_pos (sub_pos.mpr hst)
    (sub_pos.mpr ((mul_le_of_le_one_right (by positivity : 0 ≤ s ^ (p-1)) hb.le).trans_lt ha))
  have hf := mul_pos (sub_pos.mpr hh)
    (sub_pos.mpr ((mul_le_of_le_one_right h₁.le ht.2.le).trans_lt hs.2))
  unfold record
  rw [power_step h₁.le hp, power_step h₂.le hp]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [he,hf]

theorem station (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    ∃! r, r ∈ Ioo (0 : ℝ) 1 ∧ record p r = d := by
  have hq : 0 < p-1 := by linarith
  have h0 : 0 < p := by linarith
  have hc : ContinuousOn (record p) (Icc 0 1) := by
    exact ((continuousOn_id' _).add ((continuousOn_id' _).rpow_const (fun _ _ => .inr hq.le))).div
      (continuousOn_const.add ((continuousOn_id' _).rpow_const (fun _ _ => .inr h0.le)))
      (fun x hx => by have := hx.1; dsimp; positivity)
  have hL : record p 0 = 0 := by simp [record, Real.zero_rpow hq.ne']
  have hR : record p 1 = 1 := by norm_num [record]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc
    (show d ∈ Icc (record p 0) (record p 1) by rw [hL,hR]; exact ⟨hd.1.le,hd.2.le⟩)
  have hi : r ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hr.1.lt_of_ne ?_, hr.2.lt_of_ne ?_⟩
    · rintro rfl; exact hd.1.ne (hL.symm.trans he)
    · rintro rfl; exact hd.2.ne (he.symm.trans hR)
  exact ⟨r, ⟨hi,he⟩, fun _ h => (record_strict hp).injOn h.1 hi (h.2.trans he.symm)⟩

open Classical in
def radius (d p : ℝ) : ℝ :=
  if h : d ∈ Ioo (0 : ℝ) 1 ∧ 1 < p then (station h.1 h.2).choose else 0

def curve (d p : ℝ) : ℝ := profile d p (radius d p)

theorem radius_spec (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    radius d p ∈ Ioo (0 : ℝ) 1 ∧ record p (radius d p) = d := by
  rw [radius, dite_eq_left ⟨hd,hp⟩]
  exact (station hd hp).choose_spec.1

theorem cutoff_spec (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    cutoff d p ∈ Ioo (0 : ℝ) 1 ∧ cutoff d p ^ (p-1) = d := by
  have hd' := hd.1
  have hq := sub_pos.mpr hp
  unfold cutoff
  refine ⟨⟨by positivity, Real.rpow_lt_one hd'.le hd.2 (by positivity)⟩, ?_⟩
  rw [← Real.rpow_mul hd'.le, one_div, inv_mul_cancel₀ hq.ne', Real.rpow_one]

theorem record_bounds (hp : 1 < p) (hs : s ∈ Ioo (0 : ℝ) 1) :
    s ^ (p-1) ≤ record p s ∧ record p s ≤ s ^ (p-1) + s := by
  have h := hs.1
  have hx := Real.rpow_lt_one h.le hs.2 (sub_pos.mpr hp)
  have hy : 0 ≤ s ^ (p-1) := by positivity
  unfold record
  constructor
  · rw [le_div_iff₀ (by positivity), power_step h.le hp]
    nlinarith only [mul_nonneg h.le (show 0 ≤ 1 - (s ^ (p-1))^2 by nlinarith)]
  · rw [add_comm (s ^ (p-1)) s]
    exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))

theorem radius_le (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) : radius d p ≤ cutoff d p := by
  obtain ⟨hr,he⟩ := radius_spec hd hp
  obtain ⟨hc,hf⟩ := cutoff_spec hd hp
  by_contra! hh
  exact (Real.rpow_lt_rpow hc.1.le hh (sub_pos.mpr hp)).not_ge
    ((record_bounds hp hr).1.trans (he.trans hf.symm).le)

theorem gain_profile (d p s : ℝ) :
    gain d p s = log 2 / 2 * (1 - profile d p s) := by
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  unfold gain profile
  simp only [div_eq_mul_inv]
  field_simp
  ring

theorem gain_zero (d : ℝ) (hp : 1 < p) : gain d p 0 = 0 := by
  simp [gain, Real.zero_rpow (by linarith : p ≠ 0)]

theorem gain_deriv (d : ℝ) (hp : 1 < p) (hs : 0 ≤ s) (hs' : s < 1) :
    HasDerivAt (gain d p) ((d - record p s) / (1-s^2)) s := by
  have hn := sub_pos.mpr hs'
  have ht : 0 < 1 - s ^ 2 := by nlinarith
  have hp' : 0 < p := by linarith
  have hid := hasDerivAt_id' s
  have h₁ := (hid.const_add 1).log (by dsimp; positivity)
  have h₂ := (hid.const_sub 1).log hn.ne'
  have h₃ := ((hid.rpow_const (.inr hp.le)).const_add 1).log (by dsimp; positivity)
  unfold gain
  convert ((h₁.const_mul ((1+d)/2)).add (h₂.const_mul ((1-d)/2))).sub (h₃.div_const p) using 1
  unfold record
  rw [power_step hs hp]
  field_simp
  ring


/-- A comparison of primitives on a closed interval. -/
theorem compare_primitive {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Icc a b, ∃ v, HasDerivAt f v s ∧ (s ∈ Ioo a b → 0 ≤ v)) :
    f a ≤ f b := by
  have hm : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun s hs => (h s hs).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun s hs => (h s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨v,hv,he⟩ := h s (interior_subset hs)
      rw [hv.deriv]
      exact he (by rwa [interior_Icc] at hs)
  exact hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

theorem gain_increasing (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    StrictMonoOn (gain d p) (Icc 0 (radius d p)) := by
  obtain ⟨hr,he⟩ := radius_spec hd hp
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x hx => (gain_deriv d hp hx.1 (hx.2.trans_lt hr.2)).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    intro x hx
    have hx' := hx.2.trans hr.2
    have hx0 := hx.1
    rw [(gain_deriv d hp hx0.le hx').deriv]
    exact div_pos (sub_pos.mpr ((record_strict hp ⟨hx0,hx'⟩ hr hx.2).trans_eq he))
      (by nlinarith)

theorem gain_max (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) (ht : t ∈ Ico (0 : ℝ) 1) :
    gain d p t ≤ gain d p (radius d p) := by
  obtain ⟨hr,he⟩ := radius_spec hd hp
  rcases le_total t (radius d p) with h|h
  · exact (gain_increasing hd hp).monotoneOn ⟨ht.1,h⟩ ⟨hr.1.le,le_rfl⟩ h
  have hc : (-gain d p) (radius d p) ≤ (-gain d p) t := by
    apply compare_primitive h
    intro x hx
    have hx0 := hr.1.trans_le hx.1
    have hx' := hx.2.trans_lt ht.2
    refine ⟨_, (gain_deriv d hp hx0.le hx').neg, fun _ => neg_nonneg.mpr ?_⟩
    apply div_nonpos_of_nonpos_of_nonneg _ (by nlinarith)
    exact sub_nonpos.mpr (he.symm.trans_le
      ((record_strict hp).monotoneOn hr ⟨hx0,hx'⟩ hx.1))
  exact neg_le_neg_iff.mp hc

theorem curve_lt_one (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) : curve d p < 1 := by
  have hr := (radius_spec hd hp).1.1
  have h := gain_increasing hd hp ⟨le_rfl,hr.le⟩ ⟨hr.le,le_rfl⟩ hr
  rw [gain_zero d hp, gain_profile] at h
  exact sub_pos.mp (pos_of_mul_pos_right h
    (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)))

def primitive (d p s : ℝ) : ℝ := d*s - s^p/p

theorem primitive_deriv (d : ℝ) (hp : 1 < p) (s : ℝ) :
    HasDerivAt (primitive d p) (d - s ^ (p-1)) s := by
  have hid := hasDerivAt_id' s
  have h0 : 0 < p := by linarith
  exact ((hid.const_mul d).sub ((hid.rpow_const (.inr hp.le)).div_const p)).congr_deriv
    (by field_simp)

theorem primitive_cutoff (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    primitive d p (cutoff d p) = area d p := by
  obtain ⟨hc,he⟩ := cutoff_spec hd hp
  have h0 : 0 < p := by linarith
  rw [primitive, power_step hc.1.le hp, he, area]
  field_simp

theorem primitive_zero (d : ℝ) (hp : 1 < p) : primitive d p 0 = 0 := by
  simp [primitive, Real.zero_rpow (by linarith : p ≠ 0)]

theorem area_upper (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    gain d p (radius d p) ≤ area d p / (1 - cutoff d p ^ 2) := by
  obtain ⟨hc,he⟩ := cutoff_spec hd hp
  have hr := (radius_spec hd hp).1
  have hrc := radius_le hd hp
  have hc0 := hc.1
  have hc1 := hc.2
  have hden : 0 < 1 - cutoff d p ^ 2 := by nlinarith
  let u (x : ℝ) := primitive d p x / (1 - cutoff d p ^ 2)
  have hu (x : ℝ) := (primitive_deriv d hp x).div_const (1 - cutoff d p ^ 2)
  have h₁ : (u - gain d p) 0 ≤ (u - gain d p) (radius d p) := by
    apply compare_primitive hr.1.le
    intro x hx
    have hx' := hx.2.trans hrc
    have hlt := hx'.trans_lt hc1
    refine ⟨_,(hu x).sub (gain_deriv d hp hx.1 hlt), ?_⟩
    intro hx0
    apply sub_nonneg.mpr
    have hh := (record_bounds hp ⟨hx0.1,hlt⟩).1
    apply div_le_div₀ _ (by linarith) hden
    · nlinarith [hx.1]
    · exact sub_nonneg.mpr ((Real.rpow_le_rpow hx.1 hx' (by linarith)).trans he.le)
  have h₂ : u (radius d p) ≤ u (cutoff d p) := by
    apply compare_primitive hrc
    intro x hx
    refine ⟨_,hu x,fun _ => div_nonneg ?_ hden.le⟩
    exact sub_nonneg.mpr ((Real.rpow_le_rpow (hr.1.le.trans hx.1) hx.2 (by linarith)).trans he.le)
  simp only [Pi.sub_apply,u,primitive_zero d hp,gain_zero d hp,zero_div,primitive_cutoff hd hp] at h₁ h₂
  linarith

theorem area_lower (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    area d p - cutoff d p ^ 2 / (2 * (1 - cutoff d p ^ 2)) ≤ gain d p (radius d p) := by
  obtain ⟨hc,he⟩ := cutoff_spec hd hp
  have hc0 := hc.1
  have hc1 := hc.2
  have hden : 0 < 1 - cutoff d p ^ 2 := by nlinarith
  let v (x : ℝ) := x ^ 2 / (2 * (1 - cutoff d p ^ 2))
  have hv (x : ℝ) : HasDerivAt v (x / (1 - cutoff d p ^ 2)) x := by
    exact (((hasDerivAt_id' x).pow 2).div_const (2 * (1 - cutoff d p ^ 2))).congr_deriv
      (by norm_num; field_simp)
  have h : (gain d p - primitive d p + v) 0 ≤ (gain d p - primitive d p + v) (cutoff d p) := by
    apply compare_primitive hc0.le
    intro x hx
    have hx1 := hx.2.trans_lt hc1
    have hx0 := hx.1
    have hx' := hx.2
    refine ⟨_,((gain_deriv d hp hx0 hx1).sub (primitive_deriv d hp x)).add (hv x), ?_⟩
    intro hi
    have hpos : 0 < 1 - x ^ 2 := by nlinarith
    have ha : d - x ^ (p-1) ≤ (d - x ^ (p-1)) / (1 - x ^ 2) :=
      le_div_self (sub_nonneg.mpr ((Real.rpow_le_rpow hx0 hx' (by linarith)).trans he.le))
        hpos (by nlinarith)
    have hb : x / (1 - x ^ 2) ≤ x / (1 - cutoff d p ^ 2) :=
      div_le_div_of_nonneg_left hx0 hden (by nlinarith)
    have ho := (record_bounds hp ⟨hi.1,hx1⟩).2
    have hl := div_le_div_of_nonneg_right
      (show d - x ^ (p-1) - x ≤ d - record p x by linarith) hpos.le
    rw [sub_div (d - x ^ (p-1))] at hl
    linarith
  apply le_trans _ (gain_max hd hp ⟨hc0.le,hc1⟩)
  simp only [Pi.sub_apply,Pi.add_apply,v,primitive_zero d hp,gain_zero d hp,primitive_cutoff hd hp,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at h
  linarith

/-- Lemma 6.1, (18), with the cut-off and area of p. 11. -/
theorem sandwich (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    area d p - cutoff d p ^ 2 / (2 * (1 - cutoff d p ^ 2)) ≤ log 2 / 2 * (1 - curve d p) ∧
    log 2 / 2 * (1 - curve d p) ≤ area d p / (1 - cutoff d p ^ 2) := by
  rw [curve, ← gain_profile]
  exact ⟨area_lower hd hp, area_upper hd hp⟩

abbrev Overlap := Ioo (0 : ℝ) 1
abbrev Parameter := Ioo (1 : ℝ) 2
/-- The explicit k+1 test overlaps from p. 3. -/
def testPoint {k : ℕ} (i : Fin (k+1)) : Overlap :=
  ⟨((i.val:ℝ) + 1) / ((k:ℝ) + 2), by
    have hi : (i.val:ℝ) < k + 1 := by exact_mod_cast i.isLt
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩⟩

def leading (d p : ℝ) : ℝ := 2 * (p-1) / (p * log 2) * d ^ (p / (p-1))
def slope (p s : ℝ) : ℝ := (s ^ (p-1) - s) / (1-s^p)
def coeff (p r : ℝ) : ℝ := (1 + r^p) ^ (2 / p - 1)
def diagH (p r : ℝ) : ℝ := coeff p r * (1-r^p) / (1-r^2)
def offH (p r : ℝ) : ℝ := coeff p r * (r^(p-1)-r) / (1-r^2)
def form (p r x y : ℝ) : ℝ := diagH p r * (x^2 + y^2) + 2 * offH p r * x * y
def objective (p r s : ℝ) : ℝ := form p r 1 s / (1+s^p) ^ (2/p)
def prob (d e : ℝ) := (1 + e*d) / 2
def tau (p r e : ℝ) := (1 + e*r)^2 / (2 * (1 + r^p) ^ (2/p))
def witness (p r e : ℝ) := coeff p r * (1 + e*r^(p-1)) / (1 + e*r)
def bits (x : ℝ) := log x / log 2
def bellEntropy (d : ℝ) := -prob d 1 * bits (prob d 1) - prob d (-1) * bits (prob d (-1))
def shift (d p r : ℝ) :=
  prob d 1 * bits (witness p r 1) + prob d (-1) * bits (witness p r (-1))
end Mregs
