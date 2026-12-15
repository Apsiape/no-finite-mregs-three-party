import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

section Accounting
/-! The operational accounting argument. Addition denotes a tensor product modulo
regrouping at the parties. The arrow records a sequence of finite pure-branch
approximants. Its error is the mean **squared** pure trace distance to the
whole ideal output, i.e. one minus its squared fidelity. -/
noncomputable section
open Filter Topology

namespace Mregs

structure Ensemble (S : Type*) where
  n : ℕ
  w : Fin n → ℝ
  state : Fin n → S
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

structure Scenario (S : Type*) [AddCommMonoid S] where
  size : S →+ ℝ
  positive : ∀ x, 0 ≤ size x
  dist : S → S → ℝ
  pair : Fin 3 → S
  permits : S → Ensemble S → Prop

variable {S : Type*} [AddCommMonoid S] {k : ℕ}

def bundle (g : Fin k → S) (a : Fin k → ℕ) : S := ∑ i, a i • g i

def value (v : Fin k → ℝ) (a : Fin k → ℝ) : ℝ := ∑ i, a i * v i

def Rates (n : ℕ → ℕ) (a : ℕ → Fin k → ℕ) (x : Fin k → ℝ) : Prop :=
  ∀ i, Tendsto (fun j => (a j i : ℝ) / n j) atTop (𝓝 (x i))

/-- The auxiliary qubit pairs are paid separately on each of the three links. -/
def Arrow (T : Scenario S) (n : ℕ → ℕ) (src dst : ℕ → S) : Prop :=
  ∃ (q : ℕ → Fin 3 → ℕ) (o : ℕ → Ensemble S),
    Rates n q 0 ∧ (∀ j, T.permits (src j + bundle T.pair (q j)) (o j)) ∧
    (∀ j i, T.size ((o j).state i) = T.size (dst j)) ∧
    Tendsto (fun j => ∑ i, (o j).w i * T.dist ((o j).state i) (dst j) ^ 2) atTop (𝓝 0)

/-- Separate indices, block sizes and roundings, common first-order rates. -/
def Exchange (T : Scenario S) (g : Fin k → S) (ψ : S) (x y : Fin k → ℝ) : Prop :=
  (0 ≤ x ∧ 0 ≤ y) ∧
  (∃ (n : ℕ → ℕ) (a b : ℕ → Fin k → ℕ),
    Tendsto n atTop atTop ∧ Rates n a x ∧ Rates n b y ∧
    Arrow T n (fun j => n j • ψ + bundle g (b j)) (fun j => bundle g (a j))) ∧
  (∃ (m : ℕ → ℕ) (a b : ℕ → Fin k → ℕ),
    Tendsto m atTop atTop ∧ Rates m a x ∧ Rates m b y ∧
    Arrow T m (fun j => bundle g (a j)) (fun j => m j • ψ + bundle g (b j)))

def Generates (T : Scenario S) (g : Fin k → S) (ψ : S) : Prop := ∃ x y, Exchange T g ψ x y

/-- The normalization and uniform modulus used in Sections 3 and 7. -/
structure Good (T : Scenario S) (E : S →+ ℝ) : Prop where
  bounds : ∀ x, 0 ≤ E x ∧ E x ≤ T.size x
  average : ∀ x o, T.permits x o → ∑ i, o.w i * E (o.state i) ≤ E x
  continuous : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y, T.size x = T.size y → (T.dist x y) ^ 2 < δ →
      |E y - E x| ≤ ε * (1 + T.size y)

variable {T : Scenario S} {E : S →+ ℝ} {n : ℕ → ℕ}

theorem output_bound (hE : Good T E) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x y : S) (o : Ensemble S), T.permits x o →
    (∀ i, T.size (o.state i) = T.size y) →
    E y ≤ E x + (ε + (∑ i, o.w i * T.dist (o.state i) y ^ 2) / δ) * (1 + T.size y) := by
  obtain ⟨δ, hd, hc⟩ := hE.continuous ε he
  refine ⟨δ, hd, ?_⟩
  intro x y o hp hs
  have hi (i : Fin o.n) : o.w i * E y ≤ o.w i * E (o.state i) +
      (o.w i * ε + (o.w i * T.dist (o.state i) y ^ 2) / δ) * (1 + T.size y) := by
    have hy := T.positive y
    have hw := o.nonneg i
    have hb : E y - E (o.state i) ≤
        (ε + T.dist (o.state i) y ^ 2 / δ) * (1 + T.size y) := by
      by_cases ht : T.dist (o.state i) y ^ 2 < δ
      · exact (le_abs_self _).trans ((hc _ _ (hs i) ht).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
      · have ht' := (one_le_div hd).mpr (le_of_not_gt ht)
        have hz := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ ε +
          T.dist (o.state i) y ^ 2 / δ by linarith) (show 0 ≤ 1 + T.size y by positivity)
        linarith [(hE.bounds y).2, (hE.bounds (o.state i)).1]
    simp only [div_eq_mul_inv] at hb ⊢
    linarith only [mul_le_mul_of_nonneg_left hb hw]
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.sum_mul, o.total, one_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_add_distrib, ← Finset.sum_mul, o.total, one_mul, ← Finset.sum_div] at hall
  exact hall.trans (add_le_add (hE.average x o hp) le_rfl)


theorem bundle_limit {a : ℕ → Fin k → ℕ} {x : Fin k → ℝ} (ha : Rates n a x)
    (E : S →+ ℝ) (g : Fin k → S) :
    Tendsto (fun j => E (bundle g (a j)) / (n j : ℝ)) atTop (𝓝 (value (E ∘ g) x)) := by
  have h : Tendsto (fun j => ∑ i, ((a j i : ℝ) / n j) * E (g i)) atTop
      (𝓝 (∑ i, x i * E (g i))) :=
    tendsto_finsetSum _ (fun i _ => (ha i).mul_const _)
  apply h.congr
  intro j
  simp only [bundle, map_sum, map_nsmul, nsmul_eq_mul, Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem combined_limit {a : ℕ → Fin k → ℕ} {x : Fin k → ℝ} (hn : Tendsto n atTop atTop)
    (ha : Rates n a x) (E : S →+ ℝ) (g : Fin k → S) (ψ : S) :
    Tendsto (fun j => E (n j • ψ + bundle g (a j)) / (n j : ℝ)) atTop
      (𝓝 (E ψ + value (E ∘ g) x)) := by
  apply ((tendsto_const_nhds (x := E ψ)).add (bundle_limit ha E g)).congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
  change 0 < n j at hj
  have hj' : (n j : ℝ) ≠ 0 := by positivity
  rw [map_add, map_nsmul, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hj']

theorem arrow_limit {src dst : ℕ → S} {a b l : ℝ} (hE : Good T E)
    (hn : Tendsto n atTop atTop) (hop : Arrow T n src dst)
    (hi : Tendsto (fun j => E (src j) / (n j : ℝ)) atTop (𝓝 a))
    (ho : Tendsto (fun j => E (dst j) / (n j : ℝ)) atTop (𝓝 b))
    (hd : Tendsto (fun j => T.size (dst j) / (n j : ℝ)) atTop (𝓝 l)) : b ≤ a := by
  obtain ⟨q,o,hq,hp,hs,hf⟩ := hop
  have hq' := bundle_limit hq E T.pair
  simp only [value, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hq'
  have hdim := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.comp hn : Tendsto (fun j => (n j : ℝ)) atTop atTop)
  have main (ε : ℝ) (he : 0 < ε) : b ≤ a + ε * l := by
    obtain ⟨δ,hδ,h⟩ := output_bound hE he
    have ht := (hi.add hq').add (((tendsto_const_nhds (x := ε)).add
      (hf.div_const δ)).mul (hdim.add hd))
    simp only [zero_div, add_zero, zero_add] at ht
    apply le_of_tendsto_of_tendsto ho ht
    filter_upwards with j
    have v := div_le_div_of_nonneg_right (h _ _ _ (hp j) (hs j))
      (Nat.cast_nonneg (α := ℝ) (n j))
    rw [map_add] at v
    simp only [Function.comp_apply]
    convert v using 1
    ring
  have hh : Tendsto (fun ε : ℝ => a + ε * l) (𝓝[>] 0) (𝓝 (a + 0 * l)) :=
    tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.mul_const _)
  rw [zero_mul, add_zero] at hh
  exact ge_of_tendsto hh (eventually_mem_nhdsWithin.mono (fun ε he => main ε he))

/-- Analogue of (20) with a fully additive measure and convergent gross rates. -/
theorem balance {g : Fin k → S} {ψ : S} {x y : Fin k → ℝ} (hE : Good T E)
    (h : Exchange T g ψ x y) : E ψ = value (E ∘ g) (x - y) := by
  obtain ⟨_, ⟨n,a,b,hn,ha,hb,hf⟩, ⟨m,c,d,hm,hc,hd,hr⟩⟩ := h
  have f := arrow_limit hE hn hf (combined_limit hn hb E g ψ)
    (bundle_limit ha E g) (bundle_limit ha T.size g)
  have r := arrow_limit hE hm hr (bundle_limit hc E g)
    (combined_limit hm hd E g ψ) (combined_limit hm hd T.size g ψ)
  have eq : value (E ∘ g) (x-y) = value (E ∘ g) x - value (E ∘ g) y := by
    simp only [value, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [eq]
  linarith

def evalRates {P : Type} (E : P → S →+ ℝ) (g : Fin k → S) :
    (Fin k → ℝ) →ₗ[ℝ] (P → ℝ) where
  toFun x p := value (E p ∘ g) x
  map_add' x y := by ext p; simp [value, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext p; simp [value, Finset.mul_sum, mul_assoc]

/-- Finiteness and a cardinal bound for the entire generated subset. -/
theorem count {P D : Type} (g : Fin k → S) (X : D → S)
    (E : P → S →+ ℝ) (hE : ∀ p, Good T (E p))
    (hi : LinearIndependent ℝ (fun d p => E p (X d))) :
    Finite {d // Generates T g (X d)} ∧ Nat.card {d // Generates T g (X d)} ≤ k := by
  let I := {d // Generates T g (X d)}
  have hs (i : I) : ∃ z, evalRates E g z = fun p => E p (X i.val) := by
    obtain ⟨x,y,hxy⟩ := i.property
    exact ⟨x-y, funext fun p => (balance (hE p) hxy).symm⟩
  choose z hz using hs
  have hz' : LinearIndependent ℝ z := by
    apply LinearIndependent.of_comp (evalRates E g)
    rw [show evalRates E g ∘ z = (fun d p => E p (X d)) ∘ (Subtype.val : I → D) from funext hz]
    exact hi.comp _ Subtype.val_injective
  let : Finite I := hz'.finite
  let := Fintype.ofFinite I
  refine ⟨inferInstance, ?_⟩
  simpa only [Nat.card_eq_fintype_card, Module.finrank_pi, Fintype.card_fin] using
    hz'.fintype_card_le_finrank


/-- Passing to a diagonal sequence for arrows in the closure of finite
instruments. The tolerance at a given block can be arbitrarily small. -/
theorem closure_arrow {src dst : ℕ → S} {q : ℕ → Fin 3 → ℕ} {err : ℕ → ℝ}
    (hcost : Rates n q 0) (he : Tendsto err atTop (𝓝 0))
    (h : ∀ j, ∀ η : ℝ, 0 < η → ∃ o : Ensemble S,
      T.permits (src j + bundle T.pair (q j)) o ∧
      (∀ i, T.size (o.state i) = T.size (dst j)) ∧
      ∑ i, o.w i * T.dist (o.state i) (dst j) ^ 2 ≤ err j + η) :
    Arrow T n src dst := by
  have ha (j : ℕ) := h j (1 / ((j : ℝ) + 1)) (by positivity)
  choose o hp hs ht using ha
  refine ⟨q,o,hcost,hp,hs,?_⟩
  have hv : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun i => le_add_of_nonneg_right
      (by norm_num : (0 : ℝ) ≤ 1)) tendsto_natCast_atTop_atTop)
  have hu := he.add hv
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun j => Finset.sum_nonneg fun i _ => mul_nonneg ((o j).nonneg i) (sq_nonneg _)) ht

end Mregs
end
end Accounting

section Profile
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
end
end Profile

section Integral
/-! The integral representation used on p. 11. -/
noncomputable section
open Real Set
namespace Mregs

variable {d p v : ℝ}

theorem gain_integral (d : ℝ) (hp : 1 < p) (hv : v ∈ Ico (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..v, (d - record p s) / (1 - s^2)) = gain d p v := by
  have hc : ContinuousOn (record p) (Icc 0 v) := by
    exact ((continuousOn_id' _).add ((continuousOn_id' _).rpow_const (fun _ _ => .inr
      (sub_nonneg.mpr hp.le)))).div
      (continuousOn_const.add ((continuousOn_id' _).rpow_const (fun _ _ => .inr (by linarith))))
      (fun x hx => by have := hx.1; dsimp; positivity)
  have hi : ContinuousOn (fun s => (d - record p s) / (1 - s^2)) (Icc 0 v) := by
    apply (continuousOn_const.sub hc).div (continuousOn_const.sub ((continuousOn_id' _).pow 2))
    intro x hx
    have := hx.2.trans_lt hv.2
    exact ne_of_gt (show 0 < 1 - x^2 by nlinarith [hx.1])
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := gain d p) hv.1
    (fun s hs => (gain_deriv d hp hs.1 (hs.2.trans_lt hv.2)).continuousAt.continuousWithinAt)
    (fun s hs => gain_deriv d hp hs.1.le (hs.2.trans hv.2)) (hi.intervalIntegrable_of_Icc hv.1)
  rwa [gain_zero d hp, sub_zero] at ht

theorem integral_maximum (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    IsGreatest ((fun v => ∫ s in (0 : ℝ)..v, (d - record p s) / (1 - s^2)) '' Ico 0 1)
      (log 2 / 2 * (1 - curve d p)) := by
  rw [curve, ← gain_profile]
  have hr := (radius_spec hd hp).1
  refine ⟨⟨radius d p,⟨hr.1.le,hr.2⟩,gain_integral d hp ⟨hr.1.le,hr.2⟩⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (gain_integral d hp hv).trans_le (gain_max hd hp hv)

theorem cutoff_integral (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    (∫ s in (0 : ℝ)..cutoff d p, d - s ^ (p-1)) = area d p := by
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive d p)
    (f' := fun s => d - s ^ (p-1)) (a := 0) (b := cutoff d p)
    (fun s _ => primitive_deriv d hp s)
    ((continuousOn_const.sub ((continuousOn_id' _).rpow_const fun _ _ =>
      .inr (sub_nonneg.mpr hp.le))).intervalIntegrable)
  rwa [primitive_zero d hp,sub_zero,primitive_cutoff hd hp] at ht

end Mregs
end
end Integral

section Independence
/-! Right-hand limits at one and linear independence on the open parameter
interval. All limits are through real values, not just a discrete sequence. -/
noncomputable section
open Real Set Filter Topology
namespace Mregs


variable {d e p : ℝ}

theorem approach : Tendsto (fun p : ℝ => 1 / (p-1)) (𝓝[>] 1) atTop := by
  have h : Tendsto (fun p : ℝ => p-1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun p : ℝ => p) (𝓝[>] 1) (𝓝 1)).sub_const 1)
    · filter_upwards [eventually_mem_nhdsWithin] with p hp
      exact sub_pos.mpr (show 1 < p from hp)
  simpa only [Function.comp_def,one_div] using tendsto_inv_nhdsGT_zero.comp h

theorem cutoff_zero (hd : d ∈ Ioo (0 : ℝ) 1) :
    Tendsto (cutoff d) (𝓝[>] 1) (𝓝 0) :=
  (tendsto_rpow_atTop_of_base_lt_one d (by linarith [hd.1]) hd.2).comp approach

theorem cutoff_small (hd : d ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p => cutoff d p / (p-1)) (𝓝[>] 1) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-log d)
    (neg_pos.mpr (Real.log_neg hd.1 hd.2))).comp approach
  apply h.congr
  intro p
  simp only [Function.comp_apply,Real.rpow_one,neg_neg,cutoff,Real.rpow_def_of_pos hd.1]
  ring

theorem area_pos (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) : 0 < area d p := by
  have := (cutoff_spec hd hp).1.1
  have := hd.1
  have := sub_pos.mpr hp
  have : 0 < p := by linarith
  unfold area
  positivity

theorem approach_id : Tendsto (fun p : ℝ => p) (𝓝[>] 1) (𝓝 1) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem normalized_gain (hd : d ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p => (log 2 / 2 * (1 - curve d p)) / area d p) (𝓝[>] 1) (𝓝 1) := by
  have hden : Tendsto (fun p => 1 - cutoff d p ^ 2) (𝓝[>] 1) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((cutoff_zero hd).pow 2)
  have hu : Tendsto (fun p => 1 / (1 - cutoff d p ^ 2)) (𝓝[>] 1) (𝓝 1) := by
    simpa only [div_one] using! (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
  have hl : Tendsto (fun p => 1 - (cutoff d p / (p-1)) * p /
      (2 * d * (1 - cutoff d p ^ 2))) (𝓝[>] 1) (𝓝 1) := by
    have hh := hd.1
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((cutoff_small hd).mul approach_id).div (hden.const_mul (2*d)) (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with p hp
    change 1 < p at hp
    have h0 := (cutoff_spec hd hp).1.1
    have h1 := (cutoff_spec hd hp).1.2
    have h2 : 0 < 1 - cutoff d p ^ 2 := by nlinarith
    have h3 := sub_pos.mpr hp
    have h4 := hd.1
    have h5 : 0 < p := by linarith
    apply (le_div_iff₀ (area_pos hd hp)).mpr
    apply le_trans _ (sandwich hd hp).1
    apply le_of_eq
    unfold area
    field_simp
  · filter_upwards [eventually_mem_nhdsWithin] with p hp
    rw [div_le_iff₀ (area_pos hd hp)]
    convert (sandwich hd hp).2 using 1
    ring


theorem leading_eq (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    leading d p = area d p / (log 2 / 2) := by
  have h0 := sub_pos.mpr hp
  have hh : p / (p-1) = 1 / (p-1) + 1 := by field_simp; ring
  rw [leading,hh,Real.rpow_add_one hd.1.ne',area,cutoff]
  ring

/-- Equation (19), stated as a ratio tending to one. -/
theorem deficit_asymptotic (hd : d ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p => (1 - curve d p) / leading d p) (𝓝[>] 1) (𝓝 1) := by
  apply (normalized_gain hd).congr'
  filter_upwards [eventually_mem_nhdsWithin] with p hp
  rw [leading_eq hd hp,div_div_eq_mul_div]
  ring

theorem curve_one (hd : d ∈ Ioo (0 : ℝ) 1) :
    Tendsto (curve d) (𝓝[>] 1) (𝓝 1) := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have ht : Tendsto (area d) (𝓝[>] 1) (𝓝 0) := by
    simpa only [sub_self, zero_mul, zero_div] using!
      ((((approach_id.sub_const 1).mul_const d).mul (cutoff_zero hd)).div approach_id one_ne_zero)
  have hm := (tendsto_const_nhds (x := (1:ℝ))).sub
    (((normalized_gain hd).mul ht).div_const (log 2 / 2))
  rw [mul_zero,zero_div,sub_zero] at hm
  apply hm.congr'
  filter_upwards [eventually_mem_nhdsWithin] with p hp
  have ha := area_pos hd hp
  field_simp
  ring

theorem deficit_ratio (hd : d ∈ Ioo (0 : ℝ) 1) (he : e ∈ Ioo (0 : ℝ) 1) (hlt : d < e) :
    Tendsto (fun p => (1 - curve d p) / (1 - curve e p)) (𝓝[>] 1) (𝓝 0) := by
  have hr : d/e ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hd.1 he.1, (div_lt_one he.1).mpr hlt⟩
  have ht := ((normalized_gain hd).div (normalized_gain he) one_ne_zero).mul
    ((cutoff_zero hr).const_mul (d/e))
  rw [mul_zero,mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_mem_nhdsWithin] with p hp
  change 1 < p at hp
  have h1 := (cutoff_spec hd hp).1.1
  have h2 := (cutoff_spec he hp).1.1
  have h3 := hd.1
  have h4 := he.1
  have h0 := sub_pos.mpr hp
  have hh : 0 < p := by linarith
  simp only [Pi.div_apply]
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hx := sub_pos.mpr (curve_lt_one he hp)
  rw [show cutoff (d/e) p = cutoff d p / cutoff e p from Real.div_rpow h3.le h4.le _]
  unfold area
  field_simp

def values (d : Overlap) (p : Parameter) : ℝ := curve d.val p.val
def deficits (d : Overlap) (p : Parameter) : ℝ := 1 - values d p

theorem parameter_eventually : ∀ᶠ p : ℝ in 𝓝[>] 1, p ∈ Ioo (1 : ℝ) 2 :=
  eventually_mem_nhdsWithin.and (approach_id.eventually (gt_mem_nhds (by norm_num)))

/-- Corollary 6.2 for the shortfalls. -/
theorem deficits_independent : LinearIndependent ℝ deficits := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  by_contra hne
  let u := s.filter (fun j => c j ≠ 0)
  have hu : i ∈ u := Finset.mem_filter.mpr ⟨hi,hne⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image u (fun j => j.val) ⟨i,hu⟩
  obtain ⟨hms,hmc⟩ := Finset.mem_filter.mp hm
  have hterm (j : Overlap) (hj : j ∈ s) :
      Tendsto (fun p => c j * (1 - curve j.val p) / (1 - curve m.val p))
        (𝓝[>] 1) (𝓝 (if j = m then c m else 0)) := by
    by_cases h : j = m
    · subst j
      rw [ite_eq_left rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [parameter_eventually] with p hp
      rw [mul_div_cancel_right₀ _ (sub_pos.mpr (curve_lt_one m.property hp.1)).ne']
    rw [ite_eq_right h]
    by_cases hz : c j = 0
    · simp only [hz, zero_mul, zero_div]; exact tendsto_const_nhds
    have hlt := (hmax j (Finset.mem_filter.mpr ⟨hj,hz⟩)).lt_of_ne
      (fun heq => h (Subtype.ext heq))
    simpa only [mul_div_assoc, mul_zero] using
      (deficit_ratio j.property m.property hlt).const_mul (c j)
  have ht := tendsto_finsetSum s hterm
  simp only [Finset.sum_ite_eq',hms,ite_true] at ht
  apply hmc
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [parameter_eventually] with p hp
  have he := congrFun hc (⟨p,hp⟩ : Parameter)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,deficits,values,Pi.zero_apply] at he
  rw [← Finset.sum_div,he,zero_div]

/-- Corollary 6.2, for the value functions restricted to 1 < p < 2. -/
theorem values_independent : LinearIndependent ℝ values := by
  rw [linearIndependent_iff']
  intro s c hc
  have hsum (p : ℝ) (hp : p ∈ Ioo (1 : ℝ) 2) : ∑ j ∈ s, c j * curve j.val p = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,values,Pi.zero_apply] using
      congrFun hc (⟨p,hp⟩ : Parameter)
  have ha : ∑ j ∈ s, c j = 0 := by
    have ht := tendsto_finsetSum s (fun j _ => (curve_one j.property).const_mul (c j))
    simp only [mul_one] at ht
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
      (parameter_eventually.mono fun p hp => (hsum p hp).symm))
  apply linearIndependent_iff'.mp deficits_independent s c
  ext p
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,deficits,values,Pi.zero_apply,
    mul_sub,mul_one,Finset.sum_sub_distrib,ha,hsum p.val p.property,sub_zero]

theorem profile_count {S : Type*} [AddCommMonoid S] {T : Scenario S}
    {k : ℕ} (g : Fin k → S) (X : Overlap → S) (E : Parameter → S →+ ℝ)
    (hE : ∀ p, Good T (E p)) (hX : ∀ d p, E p (X d) = values d p) :
    Finite {d // Generates T g (X d)} ∧ Nat.card {d // Generates T g (X d)} ≤ k := by
  apply count g X E hE
  simp_rw [hX]
  exact values_independent


theorem missed_testPoint {S : Type*} [AddCommMonoid S] {T : Scenario S}
    {k : ℕ} (g : Fin k → S) (X : Overlap → S) (E : Parameter → S →+ ℝ)
    (hE : ∀ p, Good T (E p)) (hX : ∀ d p, E p (X d) = values d p) :
    ∃ i : Fin (k+1), ¬ Generates T g (X (testPoint i)) := by
  by_contra! h
  obtain ⟨hf,hk⟩ := profile_count g X E hE hX
  let I := {d // Generates T g (X d)}
  let f : Fin (k+1) → I := fun i => ⟨testPoint i,h i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hh : ((i.val:ℝ) + 1) / ((k:ℝ) + 2) = ((j.val:ℝ) + 1) / ((k:ℝ) + 2) :=
      congrArg (fun z : I => z.val.val) hij
    have he := add_right_cancel (div_left_inj' (by positivity : (k:ℝ)+2 ≠ 0) |>.mp hh)
    exact Fin.ext (by exact_mod_cast he)
  have hc := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hc
  exact (Nat.not_succ_le_self k) (hc.trans hk)

end Mregs
end
end Independence

section Certificate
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
end
end Certificate

section Schmidt
/-! Singular decompositions and a variational characterization valid for
arbitrary finite rectangular coefficient matrices, including a zero kernel. -/
noncomputable section
open Matrix Real
open scoped Matrix ComplexOrder
namespace Mregs

variable {A B C I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype J]

def corr (x y : A → ℂ) : ℂ := star x ⬝ᵥ y
def len2 (x : A → ℂ) : ℝ := ∑ a, ‖x a‖^2

theorem corr_self (x : A → ℂ) : corr x x = (len2 x : ℂ) := by
  simp only [corr,len2,dotProduct,Pi.star_apply,Complex.ofReal_sum,
    Complex.sq_norm,Complex.normSq_eq_conj_mul_self,Complex.star_def]

theorem len2_nonneg (x : A → ℂ) : 0 ≤ len2 x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem corr_zero (x : A → ℂ) (h : corr x x = 0) : x = 0 := by
  rw [corr_self,Complex.ofReal_eq_zero] at h
  funext i
  have hh : ‖x i‖^2 ≤ len2 x :=
    Finset.single_le_sum (f := fun i => ‖x i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  apply norm_eq_zero.mp
  change ‖x i‖ = 0
  nlinarith

theorem corr_flip (x y : A → ℂ) : star (corr x y) = corr y x := by
  simp only [corr,dotProduct,star_sum,star_mul,Pi.star_apply,star_star]

theorem corr_scale (x y : A → ℂ) (a b : ℂ) :
    corr (a • x) (b • y) = star a * b * corr x y := by
  rw [corr,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
  rfl

theorem corr_sum (x : A → ℂ) (y : I → A → ℂ) (a : I → ℂ) :
    corr x (∑ i, a i • y i) = ∑ i, a i * corr x (y i) := by
  simp only [corr,dotProduct_sum,dotProduct_smul,smul_eq_mul]

structure Frame (u : I → A → ℂ) : Prop where
  orth : ∀ i j, i ≠ j → corr (u i) (u j) = 0
  norm : ∀ i, corr (u i) (u i) = 0 ∨ corr (u i) (u i) = 1

omit [Fintype I] in
theorem frame_size {u : I → A → ℂ} (hu : Frame u) (i : I) : len2 (u i) ≤ 1 := by
  have hh := hu.norm i
  simp only [corr_self, Complex.ofReal_eq_zero,Complex.ofReal_eq_one] at hh
  rcases hh with h|h <;> linarith

theorem bessel {u : I → A → ℂ} (hu : Frame u) (x : A → ℂ) :
    ∑ i, ‖corr (u i) x‖^2 ≤ len2 x := by
  let w := ∑ i, corr (u i) x • u i
  have hproj (i : I) : corr (u i) w = corr (u i) x := by
    unfold w
    rw [corr_sum,Finset.sum_eq_single i]
    · rcases hu.norm i with h|h
      · simp [corr_zero _ h,corr]
      · rw [h,mul_one]
    · exact fun j _ h => by rw [hu.orth i j h.symm,mul_zero]
    · simp
  have hx : corr x w = ((∑ i, ‖corr (u i) x‖^2 : ℝ) : ℂ) := by
    unfold w
    rw [corr_sum,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← corr_flip (u i),Complex.star_def,Complex.mul_conj,Complex.sq_norm]
  have hw : corr w w = corr x w := by
    change corr w (∑ i, corr (u i) x • u i) = _
    rw [corr_sum]
    conv => rhs; unfold w; rw [corr_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← corr_flip (u i) w,hproj,corr_flip]
  have hrev : corr w x = corr x w := by rw [← corr_flip x w,hx,Complex.star_def,Complex.conj_ofReal]
  have hh : corr (x-w) (x-w) = corr x x - corr x w := by
    have he : corr (x-w) (x-w) = corr x x - corr x w - (corr w x - corr w w) := by
      simp only [corr,star_sub,sub_dotProduct,dotProduct_sub]
      ring
    rw [he,hrev,hw,sub_self,sub_zero]
  rw [corr_self,corr_self,hx,← Complex.ofReal_sub,Complex.ofReal_inj] at hh
  linarith [len2_nonneg (x-w)]

theorem frame_unitary [DecidableEq A] (U : unitary (Matrix A A ℂ)) :
    Frame (fun i => (U.val).col i) := by
  have h (i j : A) : corr (U.val.col i) (U.val.col j) = (1 : Matrix A A ℂ) i j := by
    rw [← Unitary.coe_star_mul_self U]
    rfl
  constructor
  · intro i j hij; rw [h,one_apply,ite_eq_right hij]
  · intro i; right; rw [h,one_apply,ite_eq_left rfl]

def amplitude (M : Matrix A B ℂ) (x : A → ℂ) (y : B → ℂ) := corr x (M *ᵥ y)

/-- A singular expansion, allowing zero columns for null directions. -/
structure Expansion (M : Matrix A B ℂ) (s : I → ℝ) (u : I → A → ℂ) (v : I → B → ℂ) : Prop where
  pos : ∀ i, 0 ≤ s i
  left : Frame u
  right : Frame v
  matchAmp : ∀ i, amplitude M (u i) (v i) = (s i : ℂ)
  reconstruct : ∀ x, M *ᵥ x = ∑ i, ((s i : ℂ) * corr (v i) x) • u i

open Classical in
def singular (M : Matrix A B ℂ) (i : B) : ℝ :=
  √((posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i)

theorem singular_nonneg (M : Matrix A B ℂ) (i : B) : 0 ≤ singular M i := Real.sqrt_nonneg _

theorem corr_image (M : Matrix A B ℂ) (x y : B → ℂ) :
    corr (M *ᵥ x) (M *ᵥ y) = corr x ((Mᴴ * M) *ᵥ y) := by
  rw [corr,star_mulVec,← dotProduct_mulVec,mulVec_mulVec]
  rfl

theorem exists_expansion (M : Matrix A B ℂ) :
    ∃ (u : B → A → ℂ) (v : B → B → ℂ), Expansion M (singular M) u v := by
  classical
  let h := (posSemidef_conjTranspose_mul_self M).isHermitian
  let V := h.eigenvectorUnitary
  let v := fun i => V.val.col i
  let s := singular M
  let u := fun i => ((s i : ℂ)⁻¹) • (M *ᵥ v i)
  have hv : Frame v := frame_unitary V
  have ev (j : B) : (Mᴴ * M) *ᵥ v j = ((s j : ℂ)^2) • v j := by
    have he : s j ^ 2 = h.eigenvalues j := Real.sq_sqrt
      ((posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg j)
    rw [← Complex.ofReal_pow,he]
    unfold v V
    rw [h.eigenvectorUnitary_col_eq, h.mulVec_eigenvectorBasis]
    rfl
  have hGram (i j : B) :
      corr (M *ᵥ v i) (M *ᵥ v j) = (s j : ℂ)^2 * corr (v i) (v j) := by
    rw [corr_image,ev,corr,corr,dotProduct_smul,smul_eq_mul]
  have hv1 (i : B) : corr (v i) (v i) = 1 := by
    have hh : corr (v i) (v i) = (star V.val * V.val) i i := rfl
    rw [hh,Unitary.coe_star_mul_self,one_apply,ite_eq_left rfl]
  have hu : Frame u := by
    constructor
    · intro i j hij
      unfold u
      rw [corr_scale,hGram,hv.orth i j hij,mul_zero,mul_zero]
    · intro i
      unfold u
      rw [corr_scale,hGram,hv1,mul_one,star_inv₀,Complex.star_def,Complex.conj_ofReal]
      by_cases hz : (s i : ℂ) = 0
      · left; simp [hz]
      · right; field_simp
  have hu' (i : B) : (s i : ℂ) • u i = M *ᵥ v i := by
    by_cases hz : (s i : ℂ) = 0
    · rw [hz,zero_smul]
      exact (corr_zero _ (by rw [hGram,hz]; simp)).symm
    · exact smul_inv_smul₀ hz _
  refine ⟨u,v,singular_nonneg M,hu,hv,?_,?_⟩
  · intro i
    change corr (u i) (M *ᵥ v i) = (s i : ℂ)
    unfold u
    rw [corr,star_smul,smul_dotProduct,smul_eq_mul,star_inv₀,Complex.star_def,
      Complex.conj_ofReal,← corr,hGram,hv1]
    by_cases hz : (s i : ℂ) = 0
    · simp [hz]
    · field_simp
  · intro x
    have hx : x = ∑ i, corr (v i) x • v i := by
      conv => lhs; rw [← Matrix.one_mulVec x,← Unitary.coe_mul_star_self V,← mulVec_mulVec]
      funext j
      simp only [mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    conv => lhs; rw [hx,Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_smul,← hu',smul_smul,mul_comm]


def mass (p : ℝ) (M : Matrix A B ℂ) := ∑ j, singular M j ^ p
def sch (p : ℝ) (M : Matrix A B ℂ) := (mass p M) ^ (1/p)

theorem mass_nn (p : ℝ) (M : Matrix A B ℂ) : 0 ≤ mass p M :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (singular_nonneg M i) _

theorem sch_nn (p : ℝ) (M : Matrix A B ℂ) : 0 ≤ sch p M :=
  Real.rpow_nonneg (mass_nn p M) _

theorem sch_pow {p : ℝ} (hp : 0 < p) (M : Matrix A B ℂ) : sch p M ^ p = mass p M := by
  rw [sch,← Real.rpow_mul (mass_nn p M),one_div,inv_mul_cancel₀ hp.ne',Real.rpow_one]

theorem bessel_right {u : I → A → ℂ} (hu : Frame u) (x : A → ℂ) :
    ∑ i, ‖corr x (u i)‖^2 ≤ len2 x := by
  have hh (i : I) : ‖corr x (u i)‖ = ‖corr (u i) x‖ := by
    rw [← corr_flip,Complex.star_def,Complex.norm_conj]
  simpa only [hh] using bessel hu x

theorem weighted_power {p : ℝ} (hp : 1 ≤ p) {w s : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 ≤ s i) (ht : ∑ i, w i ≤ 1) :
    (∑ i, w i * s i)^p ≤ ∑ i, w i * s i ^ p := by
  have hp0 := lt_of_lt_of_le zero_lt_one hp
  have h := (convexOn_rpow hp).map_add_sum_le (t := Finset.univ)
    (w := w) (p := s) (v := 1 - ∑ i, w i) (q := (0:ℝ))
    (fun i _ => hw i) (sub_add_cancel _ _) (fun i _ => hs i) (sub_nonneg.mpr ht)  (show (0:ℝ) ≤ 0 from le_rfl)
  simpa only [smul_eq_mul, mul_zero,zero_add,Real.zero_rpow hp0.ne'] using h

variable {p : ℝ} {M : Matrix A B ℂ} {s : J → ℝ} {u : J → A → ℂ} {v : J → B → ℂ}

theorem frame_test (hp : 1 ≤ p) (hM : Expansion M s u v)
    {x : I → A → ℂ} {y : I → B → ℂ} (hx : Frame x) (hy : Frame y) :
    ∑ i, ‖amplitude M (x i) (y i)‖^p ≤ ∑ j, s j ^ p := by
  let w (i : I) (j : J) := (‖corr (x i) (u j)‖^2 + ‖corr (v j) (y i)‖^2) / 2
  have hw (i j) : 0 ≤ w i j := by unfold w; positivity
  have hr (i : I) : ∑ j, w i j ≤ 1 := by
    unfold w
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    linarith [(bessel_right hM.left (x i)).trans (frame_size hx i),
      (bessel hM.right (y i)).trans (frame_size hy i)]
  have hc (j : J) : ∑ i, w i j ≤ 1 := by
    unfold w
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    linarith [(bessel hx (u j)).trans (frame_size hM.left j),
      (bessel_right hy (v j)).trans (frame_size hM.right j)]
  have ha (i : I) : ‖amplitude M (x i) (y i)‖ ≤ ∑ j, w i j * s j := by
    rw [amplitude,hM.reconstruct,corr_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hM.pos j)]
    unfold w
    linarith only [mul_nonneg (hM.pos j)
      (sq_nonneg (‖corr (x i) (u j)‖ - ‖corr (v j) (y i)‖))]
  calc
    _ ≤ ∑ i, ∑ j, w i j * s j ^ p :=
      Finset.sum_le_sum fun i _ =>
        (Real.rpow_le_rpow (norm_nonneg _) (ha i) (by linarith)).trans
          (weighted_power hp (hw i) hM.pos (hr i))
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (hM.pos j) p) (hc j)

theorem test_mass (hp : 1 ≤ p) (M : Matrix A B ℂ)
    {x : I → A → ℂ} {y : I → B → ℂ} (hx : Frame x) (hy : Frame y) :
    ∑ i, ‖amplitude M (x i) (y i)‖^p ≤ mass p M := by
  obtain ⟨_,_,h⟩ := exists_expansion M
  exact frame_test hp h hx hy

theorem mass_expansion (hp : 1 ≤ p) (hM : Expansion M s u v) :
    mass p M = ∑ j, s j ^ p := by
  obtain ⟨_,_,h⟩ := exists_expansion M
  apply le_antisymm
  · simpa only [h.matchAmp,Complex.norm_real,Real.norm_of_nonneg (singular_nonneg M _),mass]
      using frame_test hp hM h.left h.right
  · simpa only [hM.matchAmp,Complex.norm_real,Real.norm_of_nonneg (hM.pos _)]
      using test_mass hp M hM.left hM.right

theorem test_sch (hp : 1 ≤ p) (M : Matrix A B ℂ)
    {x : I → A → ℂ} {y : I → B → ℂ} (hx : Frame x) (hy : Frame y) :
    (∑ i, ‖amplitude M (x i) (y i)‖^p) ^ (1/p) ≤ sch p M :=
  Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity)
    (test_mass hp M hx hy) (div_nonneg zero_le_one (by linarith))

theorem sch_mix (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (M N : Matrix A B ℂ) :
    sch p ((a:ℂ) • M + (b:ℂ) • N) ≤ a * sch p M + b * sch p N := by
  let L := (a:ℂ) • M + (b:ℂ) • N
  obtain ⟨x,y,h⟩ := exists_expansion L
  let f (i : B) := ‖amplitude M (x i) (y i)‖
  let g (i : B) := ‖amplitude N (x i) (y i)‖
  have hp0 : 0 < p := by linarith
  have hh (i : B) : singular L i ≤ a * f i + b * g i := by
    have he : amplitude L (x i) (y i) =
        (a:ℂ) * amplitude M (x i) (y i) + (b:ℂ) * amplitude N (x i) (y i) := by
      simp only [L,amplitude,corr,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,
        dotProduct_smul,smul_eq_mul]
    rw [h.matchAmp] at he
    have hh := norm_add_le ((a:ℂ)*amplitude M (x i) (y i)) ((b:ℂ)*amplitude N (x i) (y i))
    rw [← he,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (singular_nonneg L i),Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] at hh
    exact hh
  have ff (i : B) : 0 ≤ f i := norm_nonneg _
  have gg (i : B) : 0 ≤ g i := norm_nonneg _
  have hscale (c : ℝ) (hc : 0 ≤ c) (r : B → ℝ) (hr : ∀ i, 0 ≤ r i) :
      (∑ i, (c * r i) ^ p) ^ (1/p) = c * (∑ i, r i ^ p) ^ (1/p) := by
    simp only [Real.mul_rpow hc (hr _),← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg hc _) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hr i) _),
      ← Real.rpow_mul hc,mul_one_div_cancel hp0.ne',Real.rpow_one]
  change (∑ i, singular L i ^ p) ^ (1/p) ≤ _
  refine le_trans (Real.rpow_le_rpow (mass_nn p L)
    (Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow (singular_nonneg L i) (hh i) hp0.le))
    (by positivity)) ?_
  apply (Real.Lp_add_le_of_nonneg Finset.univ hp
    (fun i _ => mul_nonneg ha (ff i)) (fun i _ => mul_nonneg hb (gg i))).trans
  rw [hscale a ha f ff,hscale b hb g gg]
  exact add_le_add (mul_le_mul_of_nonneg_left (test_sch hp M h.left h.right) ha)
    (mul_le_mul_of_nonneg_left (test_sch hp N h.left h.right) hb)

end Mregs
end
end Schmidt

section Tensor
/-! Tensor products and pinching of rectangular coefficient matrices. -/
noncomputable section
open Matrix Real
open scoped Matrix ComplexOrder
namespace Mregs

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] {p : ℝ}

def pairVec (x : A → ℂ) (y : B → ℂ) (i : A × B) := x i.1 * y i.2
def tens (M : Matrix A B ℂ) (N : Matrix C D ℂ) : Matrix (A × C) (B × D) ℂ :=
  .of fun i j => M i.1 j.1 * N i.2 j.2

theorem corr_pair (x u : A → ℂ) (y v : B → ℂ) :
    corr (pairVec x y) (pairVec u v) = corr x u * corr y v := by
  simp only [corr,dotProduct,pairVec,Pi.star_apply,star_mul,Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype I] [Fintype J] in
theorem frame_pair {u : I → A → ℂ} {v : J → B → ℂ} (hu : Frame u) (hv : Frame v) :
    Frame (fun i : I × J => pairVec (u i.1) (v i.2)) := by
  constructor
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    rw [corr_pair]
    by_cases hi : i = k
    · have hj : j ≠ l := fun he => h (Prod.ext hi he)
      rw [hv.orth _ _ hj,mul_zero]
    · rw [hu.orth _ _ hi,zero_mul]
  · rintro ⟨i,j⟩
    rw [corr_pair]
    rcases hu.norm i with h|h <;> rcases hv.norm j with g|g <;> simp [h,g]

omit [Fintype A] [Fintype C] in
theorem tens_action (M : Matrix A B ℂ) (N : Matrix C D ℂ) (x : B → ℂ) (y : D → ℂ) :
    tens M N *ᵥ pairVec x y = pairVec (M *ᵥ x) (N *ᵥ y) := by
  funext i
  simp only [tens,of_apply,pairVec,mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem expansion_entry {M : Matrix A B ℂ} {s : I → ℝ} {u : I → A → ℂ} {v : I → B → ℂ}
    (h : Expansion M s u v) (a : A) (b : B) :
    M a b = ∑ i, (s i : ℂ) * star (v i b) * u i a := by
  classical
  simpa only [mulVec_single_one,col_apply,Finset.sum_apply,corr,dotProduct_single_one,
    Pi.star_apply,Pi.smul_apply,smul_eq_mul] using congrFun (h.reconstruct (Pi.single b 1)) a

omit [Fintype A] in
theorem reconstruct_of_entries {M : Matrix A B ℂ} {s : I → ℝ} {u : I → A → ℂ} {v : I → B → ℂ}
    (h : ∀ a b, M a b = ∑ i, (s i : ℂ) * star (v i b) * u i a) (x : B → ℂ) :
    M *ᵥ x = ∑ i, ((s i : ℂ) * corr (v i) x) • u i := by
  funext a
  simp only [mulVec,dotProduct,h,Finset.sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    corr,Pi.star_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

theorem tens_expansion {M : Matrix A B ℂ} {s : I → ℝ} {u : I → A → ℂ} {v : I → B → ℂ}
    {N : Matrix C D ℂ} {t : J → ℝ} {w : J → C → ℂ} {z : J → D → ℂ}
    (h : Expansion M s u v) (g : Expansion N t w z) :
    Expansion (tens M N) (fun i : I × J => s i.1 * t i.2)
      (fun i => pairVec (u i.1) (w i.2)) (fun i => pairVec (v i.1) (z i.2)) := by
  refine ⟨fun _ => mul_nonneg (h.pos _) (g.pos _),frame_pair h.left g.left,
    frame_pair h.right g.right,?_,?_⟩
  · intro i
    rw [amplitude,tens_action,corr_pair,← amplitude,← amplitude,h.matchAmp,g.matchAmp,Complex.ofReal_mul]
  · apply reconstruct_of_entries
    intro a b
    rw [tens,of_apply,expansion_entry h,expansion_entry g,Finset.sum_mul_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [pairVec,star_mul,Complex.ofReal_mul]
    ring

theorem sch_tensor (hp : 1 ≤ p) (M : Matrix A B ℂ) (N : Matrix C D ℂ) :
    sch p (tens M N) = sch p M * sch p N := by
  obtain ⟨_,_,h⟩ := exists_expansion M
  obtain ⟨_,_,g⟩ := exists_expansion N
  have hm : mass p (tens M N) = mass p M * mass p N := by
    rw [mass_expansion hp (tens_expansion h g),mass,mass,Fintype.sum_prod_type,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Real.mul_rpow (h.pos i) (g.pos j)
  rw [sch,hm,Real.mul_rpow (mass_nn p M) (mass_nn p N)]
  rfl

def key [DecidableEq A] (i : A) := (Pi.single i (1:ℂ) : A → ℂ)

theorem frame_key [DecidableEq A] : Frame (@key A _) := by
  have h (i j : A) : corr (key i) (key j) = if i = j then 1 else 0 := by
    rw [corr,key,key,dotProduct_single_one,Pi.star_apply,Pi.single_apply]
    split <;> rename_i he <;> simp_all [eq_comm]
  exact ⟨fun i j hij => by rw [h,ite_eq_right hij],fun i => .inr (by rw [h,ite_eq_left rfl])⟩

theorem diagonal_expansion [DecidableEq A] {s : A → ℝ} (hs : ∀ i, 0 ≤ s i) :
    Expansion (diagonal (fun i => (s i : ℂ))) s key key := by
  refine ⟨hs,frame_key,frame_key,?_,?_⟩
  · intro i
    simp [amplitude,key,corr,dotProduct_single]
  · apply reconstruct_of_entries
    intro a b
    rw [Finset.sum_eq_single a]
    · by_cases h : a = b
      · simp [key,h]
      · simp [key,h,Ne.symm h]
    · intro i _ hi
      simp [key,Pi.single_apply,Ne.symm hi]
    · simp

theorem sch_diagonal (hp : 1 ≤ p) [DecidableEq A] {s : A → ℝ} (hs : ∀ i, 0 ≤ s i) :
    sch p (diagonal (fun i => (s i : ℂ))) = (∑ i, s i ^ p) ^ (1/p) := by
  rw [sch,mass_expansion hp (diagonal_expansion hs)]

def block (M : Matrix (Bool × A) (Bool × B) ℂ) (b : Bool) : Matrix A B ℂ :=
  .of fun i j => M (b,i) (b,j)

def splitFrame (u v : I → A → ℂ) (j : Bool × I) :=
  pairVec (key j.1) (if j.1 then v j.2 else u j.2)

omit [Fintype I] in
theorem split_frame {u v : I → A → ℂ} (h : Frame u) (g : Frame v) : Frame (splitFrame u v) := by
  have he (b : Bool) : corr (key b) (key b) = 1 := by simp [key,corr,dotProduct_single]
  constructor
  · rintro ⟨b,i⟩ ⟨c,j⟩ hne
    simp only [splitFrame,corr_pair]
    by_cases hb : b = c
    · subst c
      have hij : i ≠ j := fun hh => hne (Prod.ext rfl hh)
      cases b <;> simp [h.orth _ _ hij,g.orth _ _ hij]
    · rw [frame_key.orth _ _ hb,zero_mul]
  · rintro ⟨b,i⟩
    simp only [splitFrame,corr_pair,he,one_mul]
    cases b
    · exact h.norm i
    · exact g.norm i

theorem block_amp (M : Matrix (Bool × A) (Bool × B) ℂ) (x : A → ℂ) (y : B → ℂ) (b : Bool) :
    amplitude M (pairVec (key b) x) (pairVec (key b) y) = amplitude (block M b) x y := by
  cases b <;> simp [amplitude,corr,pairVec,key,block,dotProduct,mulVec,Fintype.sum_prod_type,
    Pi.single_apply]

theorem pinch (hp : 1 ≤ p) (M : Matrix (Bool × A) (Bool × B) ℂ) :
    (sch p (block M false)^p + sch p (block M true)^p) ^ (2/p) ≤ sch p M ^ 2 := by
  obtain ⟨u,v,h⟩ := exists_expansion (block M false)
  obtain ⟨w,z,g⟩ := exists_expansion (block M true)
  have hh := test_mass hp M (split_frame h.left g.left) (split_frame h.right g.right)
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm] at hh
  simp only [splitFrame,Bool.false_eq_true,ite_false,ite_true,block_amp,h.matchAmp,g.matchAmp,
    Complex.norm_real,Real.norm_of_nonneg (singular_nonneg _ _)] at hh
  have hp0 : 0 < p := by linarith
  rw [sch_pow hp0,sch_pow hp0]
  apply (Real.rpow_le_rpow (add_nonneg (mass_nn _ _) (mass_nn _ _)) hh
    (show 0 ≤ 2 / p by positivity)).trans_eq
  rw [sch,← Real.rpow_mul_natCast (mass_nn p M)]
  congr 1
  push_cast
  ring

end Mregs
end
end Tensor

section Cost
/-! Finite decompositions and their infimum. Zero and the two closure operations
encode unused weight, positive rescaling and concatenation. -/
noncomputable section
open Matrix Real
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

abbrev Op (A B : Type) := Matrix (A × B) (A × B) ℂ
def vec {A B : Type} (M : Matrix A B ℂ) (i : A × B) := M i.1 i.2
def ket {A B : Type} (M : Matrix A B ℂ) : Op A B := vecMulVec (vec M) (star (vec M))

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {p a b : ℝ} {T U : Op A B} {S : Op C D}

def grouped (T : Op A B) (S : Op C D) : Op (A × C) (B × D) :=
  .of fun i j => T (i.1.1,i.2.1) (j.1.1,j.2.1) * S (i.1.2,i.2.2) (j.1.2,j.2.2)

inductive Paid (p : ℝ) : Op A B → ℝ → Prop
  | empty : Paid p 0 0
  | pure (M : Matrix A B ℂ) : Paid p (ket M) (sch p M ^ 2)
  | join {T U : Op A B} {a b : ℝ} : Paid p T a → Paid p U b → Paid p (T+U) (a+b)
  | weight {T : Op A B} {a w : ℝ} : 0 ≤ w → Paid p T a → Paid p (w • T) (w*a)

def cost (p : ℝ) (T : Op A B) := sInf {a | Paid p T a}
def Ball (p : ℝ) (T : Op A B) : Prop := T.PosSemidef ∧ cost p T ≤ 1

theorem paid_psd (h : Paid p T a) : T.PosSemidef := by
  induction h with
  | empty => exact .zero
  | pure M => exact posSemidef_vecMulVec_self_star _
  | join _ _ h g => exact h.add g
  | weight hw _ h => exact h.smul hw

theorem paid_nn (h : Paid p T a) : 0 ≤ a := by
  induction h with
  | empty => exact le_rfl
  | pure M => exact sq_nonneg _
  | join _ _ h g => exact add_nonneg h g
  | weight hw _ h => exact mul_nonneg hw h

theorem paid_sum {I : Type} (s : Finset I) (T : I → Op A B) (a : I → ℝ)
    (h : ∀ i ∈ s, Paid p (T i) (a i)) : Paid p (∑ i ∈ s, T i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .empty
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact .join (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem paid_exists (p : ℝ) (h : T.PosSemidef) : ∃ a, Paid p T a := by
  classical
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  let M (j : A × B) : Matrix A B ℂ := .of fun a b => star (R j (a,b))
  have he : T = ∑ j, ket (M j) := by
    rw [hR,star_eq_conjTranspose]
    ext i k
    simp only [Matrix.sum_apply,ket,vec,vecMulVec_apply,Pi.star_apply,M,of_apply,star_star,
      mul_apply,conjTranspose_apply]
  rw [he]
  exact ⟨_,paid_sum Finset.univ _ (fun j => sch p (M j) ^ 2) (fun j _ => .pure _)⟩

theorem cost_le (h : Paid p T a) : cost p T ≤ a :=
  csInf_le (s := {b | Paid p T b}) ⟨0,fun _ hb => paid_nn hb⟩ h

theorem le_cost (h : T.PosSemidef) (ha : ∀ b, Paid p T b → a ≤ b) : a ≤ cost p T :=
  le_csInf (s := {b | Paid p T b}) (paid_exists p h) ha

theorem cost_nn (p : ℝ) (h : T.PosSemidef) : 0 ≤ cost p T :=
  le_cost h fun _ => paid_nn

theorem cost_add (p : ℝ) (h : T.PosSemidef) (g : U.PosSemidef) :
    cost p (T+U) ≤ cost p T + cost p U := by
  apply sub_le_iff_le_add.mp
  apply le_cost h
  intro a ha
  rw [sub_le_iff_le_add,add_comm a,← sub_le_iff_le_add]
  exact le_cost g fun b hb => by linarith only [cost_le (ha.join hb)]

theorem cost_scale_le (p : ℝ) (h : T.PosSemidef) (ha : 0 ≤ a) :
    cost p (a • T) ≤ a * cost p T := by
  rcases ha.eq_or_lt with he|ha
  · rw [← he,zero_smul,zero_mul]; exact cost_le .empty
  rw [mul_comm,← div_le_iff₀ ha]
  apply le_cost h
  intro b hb
  rw [div_le_iff₀ ha,mul_comm]
  exact cost_le (hb.weight ha.le)

theorem cost_scale (p : ℝ) (h : T.PosSemidef) (ha : 0 ≤ a) :
    cost p (a • T) = a * cost p T := by
  apply le_antisymm (cost_scale_le p h ha)
  rcases ha.eq_or_lt with he|ha
  · rw [← he,zero_mul]; exact cost_nn p (h.smul (by simp))
  have hh := cost_scale_le p (h.smul ha.le) (inv_nonneg.mpr ha.le)
  rw [inv_smul_smul₀ ha.ne',inv_mul_eq_div,le_div_iff₀ ha,mul_comm] at hh
  exact hh

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem ket_tens (M : Matrix A B ℂ) (N : Matrix C D ℂ) :
    grouped (ket M) (ket N) = ket (tens M N) := by
  ext i j
  simp only [grouped,ket,tens,of_apply,vec,vecMulVec_apply,Pi.star_apply,star_mul]
  ring

theorem paid_tens (hp : 1 ≤ p) (h : Paid p T a) (g : Paid p S b) :
    Paid p (grouped T S) (a*b) := by
  induction h with
  | empty =>
    rw [show grouped (0 : Op A B) S = 0 by ext; simp [grouped],zero_mul]
    exact .empty
  | @join T U a c ht hu it iu =>
    rw [show grouped (T+U) S = grouped T S + grouped U S from
      (by ext; simp [grouped,add_mul]),add_mul]
    exact .join it iu
  | @weight T a w hw _ ih =>
    rw [show grouped (w • T) S = w • grouped T S by ext; simp [grouped,Complex.real_smul,mul_assoc],
      mul_assoc]
    exact .weight hw ih
  | pure M =>
    induction g with
    | empty =>
      rw [show grouped (ket M) (0 : Op C D) = 0 by ext; simp [grouped],mul_zero]
      exact .empty
    | pure N =>
      rw [ket_tens,← mul_pow,← sch_tensor hp]
      exact .pure _
    | @join R S b c _ _ ir is =>
      rw [show grouped (ket M) (R+S) = grouped (ket M) R + grouped (ket M) S by
        ext; simp [grouped,mul_add],mul_add]
      exact .join ir is
    | @weight R b w hw _ ih =>
      rw [show grouped (ket M) (w • R) = w • grouped (ket M) R by
        ext; simp [grouped,Complex.real_smul,mul_left_comm],mul_left_comm]
      exact .weight hw ih

theorem cost_tens (hp : 1 ≤ p) (h : T.PosSemidef) (g : S.PosSemidef) :
    cost p (grouped T S) ≤ cost p T * cost p S := by
  have step (a : ℝ) (ha : Paid p T a) : cost p (grouped T S) ≤ a * cost p S := by
    rcases (paid_nn ha).eq_or_lt with hz|hz
    · obtain ⟨b,hb⟩ := paid_exists p g
      simpa only [← hz,zero_mul] using cost_le (paid_tens hp ha hb)
    rw [mul_comm,← div_le_iff₀ hz]
    exact le_cost g fun b hb => (div_le_iff₀ hz).mpr (by rw [mul_comm]; exact cost_le (paid_tens hp ha hb))
  rcases (cost_nn p g).eq_or_lt with hz|hz
  · obtain ⟨a,ha⟩ := paid_exists p h
    simpa only [← hz,mul_zero] using step a ha
  rw [← div_le_iff₀ hz]
  exact le_cost h fun a ha => (div_le_iff₀ hz).mpr (step a ha)

end Mregs
end
end Cost

section Atoms
/-! Removal of weights from the implementation of the finite infimum. -/
noncomputable section
open Matrix Real
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B : Type} [Fintype A] [Fintype B] {p w c : ℝ} {T : Op A B}

theorem sch_scale (hp : 1 ≤ p) (hw : 0 ≤ w) (M : Matrix A B ℂ) :
    sch p ((w:ℂ) • M) = w * sch p M := by
  obtain ⟨u,v,h⟩ := exists_expansion M
  have he : Expansion ((w:ℂ) • M) (fun i => w * singular M i) u v := by
    refine ⟨fun i => mul_nonneg hw (h.pos i),h.left,h.right,?_,?_⟩
    · intro i
      rw [amplitude,Matrix.smul_mulVec,corr,dotProduct_smul,smul_eq_mul,← corr,
        ← amplitude,h.matchAmp,Complex.ofReal_mul]
    · intro x
      rw [Matrix.smul_mulVec,h.reconstruct,Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul,Complex.ofReal_mul,mul_assoc]
  have hp0 : 0 < p := by linarith
  rw [sch,mass_expansion hp he]
  simp only [Real.mul_rpow hw (singular_nonneg M _),← Finset.mul_sum]
  change (w^p * mass p M)^(1/p) = _
  rw [Real.mul_rpow (Real.rpow_nonneg hw _) (mass_nn p M),← Real.rpow_mul hw,
    mul_one_div_cancel hp0.ne',Real.rpow_one]
  rfl

omit [Fintype A] [Fintype B] in
theorem ket_scale (hw : 0 ≤ w) (M : Matrix A B ℂ) :
    ket ((√w:ℂ) • M) = w • ket M := by
  ext
  simp only [ket,vecMulVec_apply,vec,Matrix.smul_apply,Pi.star_apply,smul_eq_mul,
    star_mul,Complex.real_smul,Complex.star_def,Complex.conj_ofReal]
  have hh : (√w : ℂ)^2 = (w:ℂ) := by rw [← Complex.ofReal_pow,Real.sq_sqrt hw]
  rw [← hh] -- replace the single external scale
  ring

/-- The two ways of enumerating the prices in equation (10) agree. -/
theorem paid_iff_finite (hp : 1 ≤ p) :
    Paid p T c ↔ ∃ (I : Type) (_ : Fintype I) (M : I → Matrix A B ℂ),
      T = ∑ i, ket (M i) ∧ c = ∑ i, sch p (M i) ^ 2 := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨Empty,inferInstance,fun _ => 0,by simp,by simp⟩
    | pure M => exact ⟨Unit,inferInstance,fun _ => M,by simp,by simp⟩
    | join _ _ h g =>
      obtain ⟨I,f,M,rfl,rfl⟩ := h
      obtain ⟨J,g,N,rfl,rfl⟩ := g
      exact ⟨I ⊕ J,inferInstance,Sum.elim M N,by simp [Fintype.sum_sum_type],
        by simp [Fintype.sum_sum_type]⟩
    | @weight T c w hw _ h =>
      obtain ⟨I,f,M,rfl,rfl⟩ := h
      refine ⟨I,f,fun i => (√w:ℂ) • M i,?_,?_⟩
      · simp only [ket_scale hw,Finset.smul_sum]
      · simp only [sch_scale hp (Real.sqrt_nonneg w),mul_pow,Real.sq_sqrt hw,Finset.mul_sum]
  · rintro ⟨I,f,M,rfl,rfl⟩
    exact paid_sum _ _ _ fun _ _ => .pure _

end Mregs
end
end Atoms

section Compression
/-! Bell compression on an arbitrary pair of spectator spaces. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B : Type} [Fintype A] [Fintype B] {p r e : ℝ}

def slot (b : Bool) (i : A × B) : (Bool × A) × (Bool × B) := ((b,i.1),(b,i.2))

/-- Matrix element in (|00⟩ + e |11⟩)/√2. -/
def clip (e : ℝ) : Op (Bool × A) (Bool × B) →ₗ[ℝ] Op A B where
  toFun T := .of fun i j =>
    (T (slot false i) (slot false j) + e * T (slot false i) (slot true j) +
     e * T (slot true i) (slot false j) + (e:ℂ)^2 * T (slot true i) (slot true j)) / (1+1)
  map_add' T U := by ext; simp only [of_apply,Matrix.add_apply]; ring
  map_smul' a T := by ext; simp only [of_apply,Matrix.smul_apply,RingHom.id_apply,Complex.real_smul]; ring

def compress (p r : ℝ) : Op (Bool × A) (Bool × B) →ₗ[ℝ] Op A B :=
  witness p r 1 • clip 1 + witness p r (-1) • clip (-1)

def mix (a b : ℝ) (M : Matrix (Bool × A) (Bool × B) ℂ) :=
  (a:ℂ) • block M false + (b:ℂ) • block M true

omit [Fintype A] [Fintype B] in
theorem clip_pure (e : ℝ) (M : Matrix (Bool × A) (Bool × B) ℂ) :
    clip e (ket M) = (1/2 : ℝ) • ket (mix 1 e M) := by
  ext i j
  simp only [clip,LinearMap.coe_mk,AddHom.coe_mk,of_apply,slot,ket,vecMulVec_apply,vec,mix,
    block,Matrix.smul_apply,Matrix.add_apply,Pi.star_apply,star_add,star_mul,Complex.real_smul,smul_eq_mul,
    Complex.star_def,Complex.conj_ofReal,Complex.ofReal_one]
  push_cast
  simp only [map_one]
  ring

theorem clip_psd (e : ℝ) {T : Op (Bool × A) (Bool × B)} (h : T.PosSemidef) :
    (clip e T).PosSemidef := by
  obtain ⟨a,ha⟩ := paid_exists 1 h
  clear h
  induction ha with
  | empty => rw [map_zero]; exact .zero
  | pure M => rw [clip_pure]; exact (paid_psd (Paid.pure (p := 1) _)).smul (by norm_num)
  | join _ _ h g => rw [map_add]; exact h.add g
  | weight hw _ h => rw [map_smul]; exact h.smul hw

omit [Fintype A] [Fintype B] in
theorem clip_identity [DecidableEq A] [DecidableEq B] (he : e = 1 ∨ e = -1) :
    clip e (1 : Op (Bool × A) (Bool × B)) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rcases he with rfl|rfl <;>
    simp [clip,slot,one_apply,Prod.mk.injEq] <;> split <;> norm_num

theorem root_weights (hp : p ∈ Ioc (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a^2 + b^2 = diagH p r ∧ 2*a*b = offH p r := by
  let x := witness p r 1
  let y := witness p r (-1)
  have h1 : 0 < x := witness_pos hp.1 hr (.inl rfl)
  have h2 : 0 < y := witness_pos hp.1 hr (.inr rfl)
  have hx : diagH p r + 1 * offH p r = x := eigenvalues hp.1 hr (.inl rfl)
  have hy : diagH p r + (-1) * offH p r = y := eigenvalues hp.1 hr (.inr rfl)
  have hxy : y ≤ x := by linarith [off_nn hp hr]
  refine ⟨(√x+√y)/2,(√x-√y)/2,by positivity,
    div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hxy)) (by norm_num),?_⟩
  constructor <;> linarith only [hx,hy,Real.sq_sqrt h1.le,Real.sq_sqrt h2.le]

omit [Fintype A] [Fintype B] in
theorem compression_pure (hp : 1 < p) (hr : r ∈ Ioo (0 : ℝ) 1)
    {a b : ℝ} (ha : a^2 + b^2 = diagH p r) (hb : 2*a*b = offH p r)
    (M : Matrix (Bool × A) (Bool × B) ℂ) :
    compress p r (ket M) = ket (mix a b M) + ket (mix b a M) := by
  simp only [compress,LinearMap.add_apply,LinearMap.smul_apply,clip_pure,
    ← eigenvalues hp hr (show (1:ℝ) = 1 ∨ 1 = -1 from .inl rfl),
    ← eigenvalues hp hr (show (-1:ℝ) = 1 ∨ -1 = -1 from .inr rfl),← ha,← hb]
  ext i j
  simp only [ket,vecMulVec_apply,vec,mix,Matrix.smul_apply,Matrix.add_apply,Pi.star_apply,
    Complex.real_smul,smul_eq_mul,Complex.star_def,map_add,map_mul,Complex.conj_ofReal]
  push_cast
  ring

theorem sharp_price (hp : p ∈ Ioc (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a^2 + b^2 = diagH p r) (hf : 2*a*b = offH p r)
    (M : Matrix (Bool × A) (Bool × B) ℂ) :
    sch p (mix a b M)^2 + sch p (mix b a M)^2 ≤ sch p M ^ 2 := by
  have hm (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      sch p (mix x y M)^2 ≤ (x * sch p (block M false) + y * sch p (block M true))^2 :=
    pow_le_pow_left₀ (sch_nn _ _) (sch_mix hp.1.le hx hy _ _) 2
  apply le_trans (add_le_add (hm a b ha hb) (hm b a hb ha))
  apply le_trans _ (pinch hp.1.le M)
  apply le_trans _ (form_bound hp hr (sch_nn _ _) (sch_nn _ _))
  rw [form,← he,← hf]
  exact le_of_eq (by ring)

theorem compress_paid (hp : p ∈ Ioc (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1)
    {T : Op (Bool × A) (Bool × B)} {c : ℝ} (h : Paid p T c) :
    ∃ b, Paid p (compress p r T) b ∧ b ≤ c := by
  induction h with
  | empty => rw [map_zero]; exact ⟨0,.empty,le_rfl⟩
  | pure M =>
    obtain ⟨a,b,ha,hb,he,hf⟩ := root_weights hp hr
    rw [compression_pure hp.1 hr he hf]
    exact ⟨_,.join (.pure _) (.pure _),sharp_price hp hr ha hb he hf M⟩
  | join _ _ h g =>
    obtain ⟨_,ha,hb⟩ := h
    obtain ⟨_,hc,hd⟩ := g
    rw [map_add]
    exact ⟨_,ha.join hc,add_le_add hb hd⟩
  | weight hw _ h =>
    obtain ⟨_,ha,hb⟩ := h
    rw [map_smul]
    exact ⟨_,ha.weight hw,mul_le_mul_of_nonneg_left hb hw⟩

/-- Lemma 5.1. The spectator indices and dimensions are unrestricted. -/
theorem compression (hp : p ∈ Ioc (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1)
    {T : Op (Bool × A) (Bool × B)} (h : T.PosSemidef) :
    cost p (witness p r 1 • clip 1 T + witness p r (-1) • clip (-1) T) ≤ cost p T := by
  apply le_cost h
  intro a ha
  obtain ⟨b,hb,hle⟩ := compress_paid hp hr ha
  exact (cost_le hb).trans hle

theorem compress_ball (hp : p ∈ Ioc (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1)
    {T : Op (Bool × A) (Bool × B)} (h : Ball p T) : Ball p (compress p r T) := by
  obtain ⟨_,ha⟩ := paid_exists p h.1
  obtain ⟨_,hb,_⟩ := compress_paid hp hr ha
  exact ⟨paid_psd hb,(compression hp hr h.1).trans h.2⟩

end Mregs
end
end Compression

section Bell
/-! The comparison on the two-qubit system and its action on an auxiliary pair. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {p r d e : ℝ} {T : Op A B} {S : Op C D}

theorem grouped_psd (h : T.PosSemidef) (g : S.PosSemidef) : (grouped T S).PosSemidef := by
  obtain ⟨_,ht⟩ := paid_exists 1 h
  obtain ⟨_,hs⟩ := paid_exists 1 g
  exact paid_psd (paid_tens le_rfl ht hs)

theorem grouped_ball (hp : 1 ≤ p) (h : Ball p T) (g : Ball p S) : Ball p (grouped T S) :=
  ⟨grouped_psd h.1 g.1,(cost_tens hp h.1 g.1).trans
    ((mul_le_of_le_one_left (cost_nn p g.1) h.2).trans g.2)⟩

def twoDiag (a b : ℝ) : Matrix Bool Bool ℂ :=
  diagonal (fun i => if i then (b : ℂ) else (a : ℂ))
def bell (e : ℝ) : Op Bool Bool := (1/(1+1):ℝ) • ket (twoDiag 1 e)
def comparison (p r : ℝ) : Op Bool Bool :=
  tau p r 1 • bell 1 + tau p r (-1) • bell (-1)
def outside : Op Bool Bool :=
  vecMulVec (key (false,true)) (star (key (false,true))) +
  vecMulVec (key (true,false)) (star (key (true,false)))

theorem bell_psd (e : ℝ) : (bell e).PosSemidef :=
  (posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/(1+1))

theorem outside_psd : outside.PosSemidef :=
  (posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)

theorem bell_complete : bell 1 + bell (-1) + outside = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [bell,outside,twoDiag,key,diagonal_apply,ket,vecMulVec_apply,vec,one_apply,Complex.real_smul,Pi.single_apply]

theorem comparison_decomp (p r : ℝ) :
    comparison p r = (1 / (2 * (1+r^p) ^ (2/p)) : ℝ) •
      (ket (twoDiag 1 r) + ket (twoDiag r 1)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [comparison,bell,tau,twoDiag,diagonal_apply,ket,vecMulVec_apply,vec,Complex.real_smul] <;> ring

theorem twoDiag_cost (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sch p (twoDiag a b)^2 = (a^p+b^p)^(2/p) := by
  have hs (i : Bool) : 0 ≤ if i then b else a := by cases i <;> assumption
  have he := sch_diagonal hp hs
  simp only [apply_ite (Complex.ofReal),Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true] at he
  rw [twoDiag,he,add_comm,← Real.rpow_mul_natCast (by positivity)]
  congr 1
  push_cast
  ring

/-- Feasibility in Lemma 4.2, including the two explicit rank-one atoms. -/
theorem comparison_paid (hp : 1 ≤ p) (hr : r ∈ Ioo (0 : ℝ) 1) :
    Paid p (comparison p r) 1 := by
  have h0 := hr.1
  have hn : 0 < (1+r^p) ^ (2/p) := by positivity
  have hh := ((Paid.pure (p := p) (twoDiag 1 r)).join
    (Paid.pure (twoDiag r 1))).weight (show (0:ℝ) ≤ 1 / (2 * (1+r^p) ^ (2/p)) by positivity)
  rw [← comparison_decomp,twoDiag_cost hp zero_le_one h0.le,twoDiag_cost hp h0.le zero_le_one,
    Real.one_rpow,add_comm (r^p) 1] at hh
  convert hh using 1
  field_simp
  ring

theorem comparison_ball (hp : 1 ≤ p) (hr : r ∈ Ioo (0 : ℝ) 1) :
    Ball p (comparison p r) :=
  ⟨paid_psd (comparison_paid hp hr),cost_le (comparison_paid hp hr)⟩

def liftOp (P : Op Bool Bool) : Op A B →ₗ[ℝ] Op (Bool × A) (Bool × B) where
  toFun := grouped P
  map_add' T U := by ext; simp [grouped,mul_add]
  map_smul' a T := by ext; simp [grouped,Complex.real_smul,mul_left_comm]

omit [Fintype A] [Fintype B] in
theorem lift_complete [DecidableEq A] [DecidableEq B] :
    liftOp (bell 1) (1 : Op A B) + liftOp (bell (-1)) 1 + liftOp outside 1 = 1 := by
  have h : ∀ P Q : Op Bool Bool, liftOp P (1 : Op A B) + liftOp Q 1 = liftOp (P+Q) 1 := by
    intros; ext; simp [liftOp,grouped,add_mul]
  rw [h,h,bell_complete]
  ext ⟨⟨i,j⟩,⟨k,l⟩⟩ ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [liftOp,grouped,one_apply,mul_ite]
  split_ifs <;> simp_all

omit [Fintype A] [Fintype B] in
theorem lift_comparison (p r : ℝ) (T : Op A B) :
    tau p r 1 • liftOp (bell 1) T + tau p r (-1) • liftOp (bell (-1)) T =
      grouped (comparison p r) T := by
  ext
  simp only [liftOp,grouped,comparison,LinearMap.coe_mk,AddHom.coe_mk,of_apply,Matrix.add_apply,
    Matrix.smul_apply,Complex.real_smul]
  ring

omit [Fintype A] [Fintype B] in
theorem clip_bell (T : Op A B) (e f : ℝ) :
    clip e (liftOp (bell f) T) = (((1+e*f)^2/4:ℝ) • T) := by
  ext i j
  simp [liftOp,grouped,clip,slot,bell,ket,vecMulVec_apply,vec,twoDiag,diagonal_apply,Complex.real_smul]
  ring

omit [Fintype A] [Fintype B] in
theorem clip_outside (T : Op A B) (e : ℝ) : clip e (liftOp outside T) = 0 := by
  ext i j
  simp [liftOp,grouped,clip,slot,outside,vecMulVec_apply,key,Pi.single_apply]

end Mregs
end
end Bell

section State
/-! The cost dominates trace. Finite-dimensional states act on effects by
positive normalized real-linear expectations. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] {p : ℝ}

theorem trace_mass (M : Matrix A B ℂ) : (ket M).trace = (mass 2 M : ℂ) := by
  classical
  have ht : (ket M).trace = (Mᴴ * M).trace := by
    rw [ket,trace_vecMulVec]
    simp only [trace,diag_apply,dotProduct,mul_apply,conjTranspose_apply,vec,Pi.star_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [ht,(posSemidef_conjTranspose_mul_self M).isHermitian.trace_eq_sum_eigenvalues,
    mass,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Real.rpow_two,singular,Real.sq_sqrt
      ((posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg i)]
    rfl

theorem trace_sch (hp : p ∈ Ioc (1 : ℝ) 2) (M : Matrix A B ℂ) :
    (ket M).trace.re ≤ sch p M ^ 2 := by
  have hp0 : 0 < p := by linarith [hp.1]
  have hx (i : B) : singular M i ≤ sch p M := by
    apply (Real.rpow_le_rpow_iff (singular_nonneg M i) (sch_nn p M) hp0).mp
    rw [sch_pow hp0]
    exact Finset.single_le_sum (f := fun i => singular M i ^ p)
      (fun i _ => Real.rpow_nonneg (singular_nonneg M i) _) (Finset.mem_univ i)
  have he (x : ℝ) (h : 0 ≤ x) : x ^ (2:ℝ) = x^p * x^((2:ℝ)-p) := by
    rw [← Real.rpow_add_of_nonneg h hp0.le (sub_nonneg.mpr hp.2),add_sub_cancel]
  rw [trace_mass,Complex.ofReal_re,← Real.rpow_two,he _ (sch_nn p M),sch_pow hp0,mass,mass,
    Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [he _ (singular_nonneg M i)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (singular_nonneg M i) (hx i) (sub_nonneg.mpr hp.2))
      (Real.rpow_nonneg (singular_nonneg M i) _)

theorem cost_trace (hp : p ∈ Ioc (1 : ℝ) 2) {T : Op A B} (h : T.PosSemidef) :
    T.trace.re ≤ cost p T := by
  apply le_cost h
  intro a ha
  clear h
  induction ha with
  | empty => simp
  | pure M => exact trace_sch hp M
  | join _ _ h g => rw [trace_add,Complex.add_re]; exact add_le_add h g
  | weight hw _ h => rw [trace_smul,Complex.real_smul,Complex.re_ofReal_mul]; exact mul_le_mul_of_nonneg_left h hw

variable [DecidableEq I]
abbrev Un (I : Type) [Fintype I] [DecidableEq I] := unitary (Matrix I I ℂ)
def proj (U : Un I) (i : I) := vecMulVec (U.val.col i) (star (U.val.col i))
def spect (U : Un I) (t : I → ℝ) := ∑ i, t i • proj U i

theorem proj_psd (U : Un I) (i : I) : (proj U i).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem proj_sum (U : Un I) : ∑ i, proj U i = 1 := by
  rw [← Unitary.coe_mul_star_self U]
  ext
  simp only [proj,Matrix.sum_apply,vecMulVec_apply,col_apply,Pi.star_apply,mul_apply]
  rfl

theorem spect_eq (U : Un I) (t : I → ℝ) :
    spect U t = U.val * diagonal (fun i => (t i:ℂ)) * star U.val := by
  ext
  simp only [spect,proj,Matrix.sum_apply,vecMulVec_apply,col_apply,Pi.star_apply,
    Matrix.smul_apply,Complex.real_smul,star_eq_conjTranspose]
  rw [mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_diagonal,conjTranspose_apply]
  ring

theorem spect_trace (U : Un I) (t : I → ℝ) : (spect U t).trace.re = ∑ i, t i := by
  rw [spect_eq,trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,trace_diagonal,
    ← Complex.ofReal_sum,Complex.ofReal_re]

theorem spect_self (U : Un I) (t : I → ℝ) : star (spect U t) = spect U t := by
  rw [spect_eq,star_mul,star_mul,star_star,← mul_assoc]
  simp [star_eq_conjTranspose,diagonal_conjTranspose,Pi.star_def]

theorem spect_mul (U : Un I) (t s : I → ℝ) :
    spect U t * spect U s = spect U (fun i => t i * s i) := by
  rw [spect_eq,spect_eq,spect_eq,← mul_assoc,← mul_assoc,mul_assoc _ (star U.val),
    Unitary.coe_star_mul_self,mul_one,mul_assoc U.val (diagonal _) (diagonal _),diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

theorem spect_add (U : Un I) (t s : I → ℝ) :
    spect U t + spect U s = spect U (fun i => t i + s i) := by
  simp only [spect,add_smul,Finset.sum_add_distrib]

theorem resolution {T : Matrix I I ℂ} (h : T.PosSemidef) :
    ∃ (U : Un I) (t : I → ℝ), (∀ i, 0 ≤ t i) ∧ T = spect U t := by
  refine ⟨h.isHermitian.eigenvectorUnitary,h.isHermitian.eigenvalues,h.eigenvalues_nonneg,?_⟩
  rw [spect_eq]
  exact h.isHermitian.spectral_theorem

variable [DecidableEq A] [DecidableEq B]

abbrev Obs (A B : Type) := Op A B →ₗ[ℝ] ℝ
structure Normal (ρ : Obs A B) : Prop where
  pos : ∀ T, T.PosSemidef → 0 ≤ ρ T
  unit : ρ 1 = 1

variable {ρ : Obs A B}

theorem expect_bound (hρ : Normal ρ) {T : Op A B} (ht : T.PosSemidef) :
    ρ T ≤ T.trace.re := by
  obtain ⟨U,t,h,he⟩ := resolution ht
  have hs : ∑ i, ρ (proj U i) = 1 := by rw [← map_sum,proj_sum,hρ.unit]
  rw [he,spect_trace,spect,map_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,smul_eq_mul]
  have hn (j : A × B) (_ : j ∈ Finset.univ) := hρ.pos _ (proj_psd U j)
  exact mul_le_of_le_one_right (h i)
    ((Finset.single_le_sum hn (Finset.mem_univ i)).trans hs.le)

theorem expect_ball (hρ : Normal ρ) (hp : p ∈ Ioc (1 : ℝ) 2) {T : Op A B} (h : Ball p T) :
    ρ T ≤ 1 := (expect_bound hρ h.1).trans ((cost_trace hp h.1).trans h.2)

end Mregs
end
end State

section Measurement
/-! Finite measurements with a nonnegative number attached to each outcome.
An outcome of positive probability must receive a strictly positive number.
Spectral measurements give the usual finite cross-entropy. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {p : ℝ} {ρ : Obs A B}

structure Measurement (A B : Type) [DecidableEq A] [DecidableEq B] where
  I : Type
  [fin : Fintype I]
  E : I → Op A B
  t : I → ℝ
  ps : ∀ i, (E i).PosSemidef
  nn : ∀ i, 0 ≤ t i
  total : ∑ i, E i = 1

attribute [instance] Measurement.fin

def candidate (m : Measurement A B) := ∑ i, m.t i • m.E i
def score (ρ : Obs A B) (m : Measurement A B) := -∑ i, ρ (m.E i) * bits (m.t i)
def covers (ρ : Obs A B) (m : Measurement A B) := ∀ i, m.t i = 0 → ρ (m.E i) = 0
def allowed (p : ℝ) (ρ : Obs A B) (m : Measurement A B) :=
  Ball p (candidate m) ∧ covers ρ m
def scores (p : ℝ) (ρ : Obs A B) := {x : ℝ | ∃ m, allowed p ρ m ∧ score ρ m = x}
def cross (p : ℝ) (ρ : Obs A B) := sInf (scores p ρ)

omit [Fintype A] [Fintype B] in
theorem prob_total (hρ : Normal ρ) (m : Measurement A B) : ∑ i, ρ (m.E i) = 1 := by
  rw [← map_sum,m.total,hρ.unit]

theorem score_nn (hp : p ∈ Ioc (1:ℝ) 2) (hρ : Normal ρ) {m : Measurement A B}
    (h : allowed p ρ m) : 0 ≤ score ρ m := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have he := expect_ball hρ hp h.1
  simp only [candidate,map_sum,map_smul,smul_eq_mul] at he
  have ht (i : m.I) :
      ρ (m.E i) * bits (m.t i) ≤ (m.t i * ρ (m.E i) - ρ (m.E i)) / log 2 := by
    rcases (m.nn i).eq_or_lt with hi|hi
    · rw [h.2 i hi.symm]; simp
    · rw [bits,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hl.le
      linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hi)
        (hρ.pos _ (m.ps i))]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i
  rw [← Finset.sum_div,Finset.sum_sub_distrib,prob_total hρ m] at hs
  exact neg_nonneg.mpr (hs.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hl.le))

theorem scores_inhabited (p : ℝ) (ρ : Obs A B) : (scores p ρ).Nonempty := by
  let c := cost p (1 : Op A B)
  have hc : 0 ≤ c := cost_nn p .one
  let a := 1 / (1 + c)
  have ha : 0 < a := by unfold a; positivity
  let m : Measurement A B := ⟨Unit,fun _ => 1,fun _ => a,fun _ => .one,fun _ => ha.le,by simp⟩
  refine ⟨_,m,⟨?_,fun i h => False.elim (ha.ne' h)⟩,rfl⟩
  have he : candidate m = a • (1 : Op A B) := by simp [candidate,m]
  rw [he]
  refine ⟨PosSemidef.one.smul ha.le,?_⟩
  rw [cost_scale p .one ha.le]
  change (1 / (1 + c)) * c ≤ 1
  field_simp
  linarith

theorem cross_le (hp : p ∈ Ioc (1:ℝ) 2) (hρ : Normal ρ) {m : Measurement A B}
    (h : allowed p ρ m) : cross p ρ ≤ score ρ m := by
  apply csInf_le (s := scores p ρ) _ ⟨m,h,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨n,hn,rfl⟩
  exact score_nn hp hρ hn

theorem le_cross {a : ℝ} (h : ∀ m, allowed p ρ m → a ≤ score ρ m) : a ≤ cross p ρ := by
  apply le_csInf (scores_inhabited p ρ)
  rintro _ ⟨m,hm,rfl⟩
  exact h m hm

theorem cross_nn (hp : p ∈ Ioc (1:ℝ) 2) (hρ : Normal ρ) : 0 ≤ cross p ρ :=
  le_cross fun _ h => score_nn hp hρ h

def spectralTest (U : Un (A × B)) (t : A × B → ℝ) (ht : ∀ i, 0 ≤ t i) : Measurement A B :=
  ⟨A × B,proj U,t,proj_psd U,ht,proj_sum U⟩

end Mregs
end
end Measurement

section Exact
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
end
end Exact

section Jensen
/-! Resolvent proof of the spectral reduction. It includes the support
condition and does not assume operator Jensen or a data-processing theorem. -/
noncomputable section
open Matrix Real Set Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {ρ : Obs A B} {a p : ℝ} {m n : Measurement A B}

def resolv (m : Measurement A B) (a : ℝ) :=
  ∑ i, (m.t i + a)⁻¹ • m.E i

def Sharp (n : Measurement A B) : Prop :=
  ∃ (U : Un (A × B)) (t : A × B → ℝ) (ht : ∀ i, 0 ≤ t i), n = spectralTest U t ht

theorem sharp_exists {T : Op A B} (h : T.PosSemidef) :
    ∃ n : Measurement A B, Sharp n ∧ candidate n = T := by
  obtain ⟨U,t,ht,he⟩ := resolution h
  exact ⟨spectralTest U t ht,⟨U,t,ht,rfl⟩,he.symm⟩

theorem sharp_resolv (hn : Sharp n) (ha : 0 < a) :
    star (resolv n a) = resolv n a ∧ resolv n a * (candidate n + a • 1) = 1 := by
  obtain ⟨U,t,ht,rfl⟩ := hn
  change star (spect U (fun i => (t i + a)⁻¹)) = spect U (fun i => (t i + a)⁻¹) ∧
    spect U (fun i => (t i + a)⁻¹) * (spect U t + a • 1) = 1
  refine ⟨spect_self _ _,?_⟩
  have hh : a • (1 : Op A B) = spect U (fun _ => a) := by
    rw [spect,← Finset.smul_sum,proj_sum]
  rw [hh,spect_add,spect_mul]
  have he (i) : (t i+a)⁻¹ * (t i+a) = 1 := inv_mul_cancel₀ (by have := ht i; positivity)
  simp only [spect,he,one_smul,proj_sum]

theorem square_bound {X R : Op A B} (hX : X.PosSemidef) (hR : star R = R) (ha : 0 < a) :
    (a⁻¹ • X - R * X - X * R + a • (R * X * R)).PosSemidef := by
  have hh := (hX.conjTranspose_mul_mul_same (1 - a • R)).smul (inv_nonneg.mpr ha.le)
  rw [← star_eq_conjTranspose,star_sub,star_one,star_smul,star_trivial,hR,sub_mul,one_mul,
    smul_mul_assoc,mul_sub,mul_one,mul_smul_comm,sub_mul,smul_mul_assoc,smul_sub,smul_sub,
    inv_smul_smul₀ ha.ne',inv_smul_smul₀ ha.ne',sub_sub_eq_add_sub] at hh
  convert hh using 1
  abel

theorem resolv_bound (h : (candidate n - candidate m).PosSemidef) (hn : Sharp n) (ha : 0 < a) :
    (resolv m a - resolv n a).PosSemidef := by
  let R := resolv n a
  obtain ⟨hR,hI⟩ := sharp_resolv hn ha
  have hs := posSemidef_sum (x := fun i =>
      (m.t i+a)⁻¹ • m.E i - R * m.E i - m.E i * R + (m.t i+a) • (R * m.E i * R))
    Finset.univ (fun i _ => square_bound (m.ps i) hR (add_pos_of_nonneg_of_pos (m.nn i) ha))
  have he : ∑ i, (m.t i + a) • (R * m.E i * R) + R * (candidate n - candidate m) * R = R := by
    have hmul (x : ℝ) (Y : Op A B) : x • (R * Y * R) = R * (x • Y) * R := by rw [mul_smul_comm,smul_mul_assoc]
    simp only [hmul,← Finset.sum_mul,← Finset.mul_sum,
      add_smul,Finset.sum_add_distrib,← Finset.smul_sum,m.total]
    change R * (candidate m + a • 1) * R + R * (candidate n - candidate m) * R = R
    rw [← add_mul,← mul_add,show candidate m + a • 1 + (candidate n - candidate m) = candidate n + a • 1 by abel,hI,one_mul]
  have hp := h.mul_mul_conjTranspose_same R
  rw [← star_eq_conjTranspose,show star R = R from hR] at hp
  replace hs := hs.add hp
  rw [Finset.sum_add_distrib,add_assoc _ (∑ i, (m.t i + a) • (R * m.E i * R)),he,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,m.total,mul_one,one_mul,sub_add_cancel] at hs
  exact hs

theorem resolv_expect (hρ : Normal ρ) (h : (candidate n - candidate m).PosSemidef) (hn : Sharp n) (ha : 0 < a) :
    ρ (resolv n a) ≤ ρ (resolv m a) := by
  have he := hρ.pos _ (resolv_bound h hn ha)
  rwa [map_sub,sub_nonneg] at he


omit [Fintype A] [Fintype B] in
theorem zero_residue (h : covers ρ m) :
    Tendsto (fun a => a * ρ (resolv m a)) (𝓝[>] 0) (𝓝 0) := by
  have hterm (i : m.I) : Tendsto (fun a : ℝ => a * ((m.t i + a)⁻¹ * ρ (m.E i)))
      (𝓝[>] 0) (𝓝 0) := by
    by_cases hz : m.t i = 0
    · simp only [h i hz,mul_zero]; exact tendsto_const_nhds
    have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.mul (((hi.const_add (m.t i)).inv₀ (by simpa)).mul_const (ρ (m.E i)))
  simpa only [resolv,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,Finset.sum_const_zero]
    using tendsto_finsetSum Finset.univ (fun i _ => hterm i)

theorem sharp_covers (hρ : Normal ρ) (h : (candidate n - candidate m).PosSemidef)
    (hn : Sharp n) (hm : covers ρ m) : covers ρ n := by
  intro i hi
  apply le_antisymm _ (hρ.pos _ (n.ps i))
  apply ge_of_tendsto (zero_residue hm)
  filter_upwards [eventually_mem_nhdsWithin] with a ha
  change 0 < a at ha
  apply le_trans _ (mul_le_mul_of_nonneg_left (resolv_expect hρ h hn ha) ha.le)
  rw [resolv,map_sum,Finset.mul_sum]
  apply le_trans _ (Finset.single_le_sum (f := fun j => a * ρ ((n.t j + a)⁻¹ • n.E j))
    (fun j _ => mul_nonneg ha.le (hρ.pos _ ((n.ps j).smul
      (inv_nonneg.mpr (add_nonneg (n.nn j) ha.le))))) (Finset.mem_univ i))
  rw [hi,zero_add,map_smul,smul_eq_mul,mul_inv_cancel_left₀ ha.ne']

def logMean (ρ : Obs A B) (m : Measurement A B) (a : ℝ) :=
  ∑ i, ρ (m.E i) * log (m.t i + a)

omit [Fintype A] [Fintype B] in
theorem log_deriv (ρ : Obs A B) (m : Measurement A B) (ha : 0 < a) :
    HasDerivAt (logMean ρ m) (ρ (resolv m a)) a := by
  rw [resolv,map_sum]
  apply HasDerivAt.fun_sum (A := fun i x => ρ (m.E i) * log (m.t i + x))
  intro i _
  have he := add_pos_of_nonneg_of_pos (m.nn i) ha
  convert ((((hasDerivAt_id' a).const_add (m.t i)).log he.ne').const_mul (ρ (m.E i))) using 1
  rw [map_smul,smul_eq_mul,one_div,mul_comm]

omit [Fintype A] [Fintype B] in
theorem log_zero (h : covers ρ m) : Tendsto (logMean ρ m) (𝓝[>] 0) (𝓝 (logMean ρ m 0)) := by
  apply tendsto_finsetSum
  intro i _
  by_cases hz : m.t i = 0
  · simp only [h i hz,zero_mul]; exact tendsto_const_nhds
  have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact (((Real.continuousAt_log (show m.t i + 0 ≠ 0 by simpa)).tendsto).comp
    (hi.const_add (m.t i))).const_mul _

omit [Fintype A] [Fintype B] in
theorem log_infty (hρ : Normal ρ) (m : Measurement A B) :
    Tendsto (fun a => logMean ρ m a - log a) atTop (𝓝 0) := by
  have hh (i : m.I) :
      Tendsto (fun a => ρ (m.E i) * log (m.t i / a + 1)) atTop (𝓝 0) := by
    have h1 := ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_div_atTop (m.t i)).add_const 1
    rw [zero_add] at h1
    simpa only [Function.comp_def,id_eq,Real.log_one,mul_zero] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (ρ (m.E i))
  have ht := tendsto_finsetSum Finset.univ (fun i _ => hh i)
  rw [Finset.sum_const_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with a ha
  have he (i : m.I) : log (m.t i / a + 1) = log (m.t i + a) - log a := by
    rw [← Real.log_div (add_pos_of_nonneg_of_pos (m.nn i) ha).ne' ha.ne',
      add_div,div_self ha.ne']
  simp only [he,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,prob_total hρ,one_mul,logMean]


theorem sharp_score (hρ : Normal ρ) (h : (candidate n - candidate m).PosSemidef)
    (hn : Sharp n) (hm : covers ρ m) : score ρ n ≤ score ρ m := by
  have hz := sharp_covers hρ h hn hm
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
      fun _ => sub_nonneg.mpr (resolv_expect hρ h hn ht0)⟩
  simp only [score,bits,← mul_div_assoc,← Finset.sum_div]
  simp only [logMean,add_zero] at he
  exact neg_le_neg (div_le_div_of_nonneg_right he (Real.log_nonneg (by norm_num)))

/-- The infimum on spectral resolutions is exactly the infimum over arbitrary
measurements. Unitary eigenbases are allowed to vary in degenerate spaces. -/
def spectralCross (p : ℝ) (ρ : Obs A B) : ℝ :=
  sInf {x : ℝ | ∃ m, Sharp m ∧ allowed p ρ m ∧ score ρ m = x}

theorem spectral_reduction (hρ : Normal ρ) (hp : p ∈ Ioc (1:ℝ) 2) :
    spectralCross p ρ = cross p ρ := by
  apply le_antisymm
  · apply le_cross
    intro m h
    obtain ⟨n,hn,he⟩ := sharp_exists h.1.1
    apply le_trans _ (sharp_score hρ (by rw [he,sub_self]; exact .zero) hn h.2)
    refine csInf_le (s := {x : ℝ | ∃ m, Sharp m ∧ allowed p ρ m ∧ score ρ m = x})
      ⟨0,?_⟩ ⟨n,hn,⟨he.symm ▸ h.1,sharp_covers hρ (by rw [he,sub_self]; exact .zero) hn h.2⟩,rfl⟩
    rintro _ ⟨_,_,ha,rfl⟩
    exact score_nn hp hρ ha
  · unfold spectralCross
    apply le_csInf
    · obtain ⟨_,m,h,rfl⟩ := scores_inhabited p ρ
      obtain ⟨n,hn,he⟩ := sharp_exists h.1.1
      exact ⟨_,n,hn,⟨he.symm ▸ h.1,sharp_covers hρ (by rw [he,sub_self]; exact .zero) hn h.2⟩,rfl⟩
    · rintro _ ⟨_,_,ha,rfl⟩
      exact cross_le hp hρ ha

/-- Proposition 5.2, equation (17), with the definition (7). -/
theorem exact_increment (hσ : Normal ρ) {d : ℝ} (hd : d ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioc (1:ℝ) 2) :
    spectralCross p (withRecord d ρ) - spectralCross p ρ = curve d p := by
  rw [spectral_reduction (record_normal hd hσ) hp,spectral_reduction hσ hp,
    cross_increment hσ hd hp,add_sub_cancel_left]

end Mregs
end
end Jensen

section Entropy
/-! Identification at the Hilbert–Schmidt endpoint. The endpoint is only used
to subtract von Neumann entropy from the cross-entropy in (7). -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {D T : Op A B} {p d : ℝ}

omit [DecidableEq A] [DecidableEq B] in
theorem paid_two {a : ℝ} (h : Paid 2 T a) : T.trace.re = a := by
  induction h with
  | empty => simp
  | pure M =>
    rw [trace_mass,Complex.ofReal_re,← Real.rpow_two,sch_pow (by norm_num : (0:ℝ) < 2)]
  | join _ _ h g => rw [trace_add,Complex.add_re,h,g]
  | weight _ _ h => rw [trace_smul,Complex.real_smul,Complex.re_ofReal_mul,h]

omit [DecidableEq A] [DecidableEq B] in
theorem cost_two (h : T.PosSemidef) : cost 2 T = T.trace.re := by
  obtain ⟨_,ha⟩ := paid_exists 2 h
  exact le_antisymm ((cost_le ha).trans (paid_two ha).ge) (le_cost h fun _ hb => (paid_two hb).le)

def expect (D : Op A B) : Obs A B where
  toFun T := (D * T).trace.re
  map_add' T U := by rw [mul_add,trace_add,Complex.add_re]
  map_smul' a T := by rw [mul_smul_comm,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]; rfl

theorem expect_pos (hD : D.PosSemidef) (hT : T.PosSemidef) : 0 ≤ expect D T := by
  classical
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT.nonneg
  change 0 ≤ (D*T).trace.re
  rw [hR,← mul_assoc,trace_mul_cycle,star_eq_conjTranspose]
  exact (Complex.nonneg_iff.mp (hD.mul_mul_conjTranspose_same R).trace_nonneg).1

theorem expect_normal (hD : D.PosSemidef) (ht : D.trace.re = 1) : Normal (expect D) := by
  refine ⟨fun _ h => expect_pos hD h,?_⟩
  change (D * 1).trace.re = _
  rwa [mul_one]

variable (U : Un (A × B)) (t : A × B → ℝ)

theorem proj_trace (i : A × B) : (proj U i).trace.re = 1 := by
  have hh : corr (U.val.col i) (U.val.col i) = (star U.val * U.val) i i := rfl
  rw [Unitary.coe_star_mul_self,one_apply,ite_eq_left rfl] at hh
  rw [proj,trace_vecMulVec,dotProduct_comm,← corr,hh,Complex.one_re]

theorem proj_normal (i : A × B) : Normal (expect (proj U i)) :=
  expect_normal (proj_psd U i) (proj_trace U i)

theorem expect_spect (T : Op A B) :
    expect (spect U t) T = ∑ i, t i * expect (proj U i) T := by
  change (spect U t * T).trace.re = _
  simp only [spect,Finset.sum_mul,smul_mul_assoc,trace_sum,trace_smul,Complex.real_smul,
    Complex.re_sum,Complex.re_ofReal_mul,expect,LinearMap.coe_mk,AddHom.coe_mk]

theorem sum_proj_expect (T : Op A B) : ∑ i, expect (proj U i) T = T.trace.re := by
  have hh := expect_spect U (fun _ => 1) T
  simp only [spect,one_smul,proj_sum,one_mul] at hh
  rw [← hh]
  change ((1 : Op A B)*T).trace.re = _
  rw [one_mul]

theorem spect_probs (i : A × B) : expect (spect U t) (proj U i) = t i := by
  rw [expect_spect,Finset.sum_eq_single i]
  · have hh : (proj U i) * (proj U i) = proj U i := by
      have he : corr (U.val.col i) (U.val.col i) = (star U.val * U.val) i i := rfl
      rw [Unitary.coe_star_mul_self,one_apply,ite_eq_left rfl] at he
      rw [proj,vecMulVec_mul_vecMulVec,← corr,he,one_smul]
    change t i * (proj U i * proj U i).trace.re = _
    rw [hh,proj_trace,mul_one]
  · intro j _ hj
    have hh : proj U j * proj U i = 0 := by
      rw [proj,proj,vecMulVec_mul_vecMulVec,← corr,(frame_unitary U).orth _ _ hj,zero_smul,vecMulVec_zero]
    change t j * (proj U j * proj U i).trace.re = _
    simp [hh]
  · simp


theorem tangent_log {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hz : y = 0 → x*w = 0) :
    (x*w)*log y ≤ (x*log x)*w + y*w - x*w := by
  rcases hx.eq_or_lt with he|hx
  · simp [← he]; exact mul_nonneg hy hw
  rcases hy.eq_or_lt with he|hy
  · have hh := (mul_eq_zero.mp (hz he.symm)).resolve_left hx.ne'
    simp [hh]
  have ht := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at ht
  linarith only [mul_le_mul_of_nonneg_right ht hw]

def shannon {I : Type} [Fintype I] (s : I → ℝ) := -∑ i, s i * bits (s i)

theorem gibbs (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1)
    {m : Measurement A B} (h : allowed 2 (expect (spect U t)) m) :
    shannon t ≤ score (expect (spect U t)) m := by
  let w (i : A × B) (j : m.I) := expect (proj U i) (m.E j)
  have hw (i j) : 0 ≤ w i j := (proj_normal U i).pos _ (m.ps j)
  have hw1 (i) : ∑ j, w i j = 1 := prob_total (proj_normal U i) m
  have hw2 (j) : ∑ i, w i j = (m.E j).trace.re := sum_proj_expect U _
  have hx (j) : expect (spect U t) (m.E j) = ∑ i, t i * w i j := expect_spect U t _
  have hz (i j) (he : m.t j = 0) : t i * w i j = 0 := by
    apply le_antisymm _ (mul_nonneg (ht i) (hw i j))
    rw [← h.2 j he,hx]
    exact Finset.single_le_sum (f := fun k => t k * w k j)
      (fun k _ => mul_nonneg (ht k) (hw k j)) (Finset.mem_univ i)
  have ht' := h.1.2
  rw [cost_two h.1.1] at ht'
  simp only [candidate,trace_sum,trace_smul,Complex.re_sum,Complex.real_smul,
    Complex.re_ofReal_mul] at ht'
  have hnorm : ∑ j, expect (spect U t) (m.E j) = 1 := by
    simp only [hx]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hw1,mul_one,hs]
  have hh (j) : expect (spect U t) (m.E j) * log (m.t j) ≤
      (∑ i, t i * log (t i) * w i j) + m.t j * (m.E j).trace.re -
        expect (spect U t) (m.E j) := by
    rw [hx,Finset.sum_mul,← hw2,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => tangent_log (ht i) (m.nn j) (hw i j) (hz i j)
  have hv := Finset.sum_le_sum (s := Finset.univ) fun j _ => hh j
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hnorm,Finset.sum_comm (γ := m.I)] at hv
  simp only [← Finset.mul_sum,hw1,mul_one] at hv
  simp only [score,shannon,bits,← mul_div_assoc,← Finset.sum_div]
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  linarith only [ht',hv]

/-- The endpoint cross-entropy is von Neumann entropy, in bits, on every
unitary diagonalization of a density matrix. -/
theorem entropy_spectral (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) :
    spectralCross 2 (expect (spect U t)) = shannon t := by
  have hD : (spect U t).PosSemidef :=
    posSemidef_sum _ fun i _ => (proj_psd U i).smul (ht i)
  have hd := expect_normal hD ((spect_trace U t).trans hs)
  have hp : (2:ℝ) ∈ Ioc (1:ℝ) 2 := ⟨by norm_num,le_rfl⟩
  have h : allowed 2 (expect (spect U t)) (spectralTest U t ht) := by
    refine ⟨⟨hD,?_⟩,?_⟩
    · change cost 2 (spect U t) ≤ 1
      rw [cost_two hD,spect_trace,hs]
    · exact fun i hi => (spect_probs U t i).trans hi
  rw [spectral_reduction hd hp]
  apply le_antisymm _ (le_cross fun _ hm => gibbs U t ht hs hm)
  apply (cross_le hp hd h).trans_eq
  change -(∑ i, expect (spect U t) (proj U i) * bits (t i)) = _
  simp only [spect_probs,shannon]

theorem von_neumann (hD : D.PosSemidef) (ht : D.trace.re = 1) :
    spectralCross 2 (expect D) = shannon hD.isHermitian.eigenvalues := by
  have he : D = spect hD.isHermitian.eigenvectorUnitary hD.isHermitian.eigenvalues := by
    rw [spect_eq]; exact hD.isHermitian.spectral_theorem
  have hs := congrArg (fun T => T.trace.re) he
  simp only [ht,spect_trace] at hs
  exact (congrArg (fun T => spectralCross 2 (expect T)) he).trans
    (entropy_spectral _ _ hD.eigenvalues_nonneg hs.symm)


def entropy (ρ : Obs A B) := spectralCross (1+1) ρ
def divergence (p : ℝ) (ρ : Obs A B) := spectralCross p ρ - entropy ρ
def marginal (p : ℝ) (ρ : Obs A B) := entropy ρ + divergence p ρ

variable {σ : Obs A B}

theorem marginal_eq (p : ℝ) (σ : Obs A B) : marginal p σ = spectralCross p σ := by
  unfold marginal divergence
  ring

/-- Equation (5). The set contains exactly the finite values. Spectral
branches of zero comparison eigenvalue must have zero input probability. -/
theorem divergence_glb (hσ : Normal σ) (hp : p ∈ Ioc (1:ℝ) 2) :
    IsGLB {x : ℝ | ∃ m, Sharp m ∧ allowed p σ m ∧ score σ m - entropy σ = x}
      (divergence p σ) := by
  rw [divergence,spectral_reduction hσ hp]
  constructor
  · rintro _ ⟨m,_,hm,rfl⟩
    exact sub_le_sub (cross_le hp hσ hm) le_rfl
  · intro a ha
    apply le_sub_iff_add_le.mpr
    apply le_cross
    intro m hm
    obtain ⟨n,hn,he⟩ := sharp_exists hm.1.1
    have hb := sharp_covers hσ (m := m) (n := n) (by rw [he,sub_self]; exact .zero) hn hm.2
    have hh : a ≤ score σ n - entropy σ := ha ⟨n,hn,⟨he.symm ▸ hm.1,hb⟩,rfl⟩
    exact (le_sub_iff_add_le.mp hh).trans (sharp_score hσ (m := m) (n := n) (by rw [he,sub_self]; exact .zero) hn hm.2)

theorem entropy_record (hσ : Normal σ) (hd : d ∈ Ioo (0:ℝ) 1) :
    entropy (withRecord d σ) = entropy σ + bellEntropy d := by
  have hp : (2:ℝ) ∈ Ioc (1:ℝ) 2 := ⟨by norm_num,le_rfl⟩
  have hh := exact_increment hσ hd hp
  rw [← entropy_shift hd hp.1] at hh
  have hr := (radius_spec hd hp.1).1.1
  have hw (e : ℝ) (he : e = 1 ∨ e = -1) : witness 2 (radius d 2) e = 1 := by
    have hx := sign_pos (radius_spec hd hp.1).1 he
    norm_num [witness,coeff]
    exact hx.ne'
  simp only [shift,hw 1 (.inl rfl),hw (-1) (.inr rfl),bits,Real.log_one,zero_div,
    mul_zero,add_zero] at hh
  unfold entropy
  rw [one_add_one_eq_two]
  linarith

/-- Proposition 5.2, equation (16). -/
theorem exact_divergence (hσ : Normal σ) (hd : d ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (1:ℝ) 2) :
    divergence p (withRecord d σ) = divergence p σ + shift d p (radius d p) := by
  have h := exact_increment hσ hd (show p ∈ Ioc (1:ℝ) 2 from ⟨hp.1,hp.2.le⟩)
  unfold divergence
  rw [entropy_record hσ hd]
  linarith only [h,entropy_shift hd hp.1]

theorem spectator_value (hσ : Normal σ) (hd : d ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (1:ℝ) 2) :
    marginal p (withRecord d σ) - marginal p σ =
      -prob d 1 * bits (tau p (radius d p) 1) - prob d (-1) * bits (tau p (radius d p) (-1)) ∧
    marginal p (withRecord d σ) - marginal p σ = curve d p := by
  rw [marginal_eq,marginal_eq,tau_profile d p (radius_spec hd hp.1).1]
  have he := exact_increment hσ hd (show p ∈ Ioc (1:ℝ) 2 from ⟨hp.1,hp.2.le⟩)
  exact ⟨he,he⟩

end Mregs
end
end Entropy

section Physical
/-! The first two displays of the paper use the split AB versus C. A pure
vector is stored with its AB coordinates as rows and C coordinates as columns. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

abbrev Triple (A B C : Type) := Matrix (A × B) C ℂ

variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] {d p : ℝ}

def reduced (ψ : Triple A B C) : Op A B := ψ * ψᴴ
def unitVec (ψ : Triple A B C) : Prop := (reduced ψ).trace.re = 1
def productVec (ψ : Triple A B C) (φ : Triple D E F) : Triple (A × D) (B × E) (C × F) :=
  .of fun i j => ψ (i.1.1,i.2.1) j.1 * φ (i.1.2,i.2.2) j.2
def pureCost (p : ℝ) (ψ : Triple A B C) := marginal p (expect (reduced ψ))

omit [DecidableEq A] [DecidableEq B] in
theorem reduced_psd (ψ : Triple A B C) : (reduced ψ).PosSemidef :=
  posSemidef_self_mul_conjTranspose ψ

theorem pure_normal {ψ : Triple A B C} (h : unitVec ψ) : Normal (expect (reduced ψ)) :=
  expect_normal (reduced_psd ψ) h

omit [Fintype A] [Fintype B] [Fintype D] [Fintype E] [DecidableEq A] [DecidableEq B] in
theorem reduced_product (ψ : Triple A B C) (φ : Triple D E F) :
    reduced (productVec ψ φ) = grouped (reduced ψ) (reduced φ) := by
  ext i j
  simp only [reduced,productVec,grouped,mul_apply,conjTranspose_apply,of_apply,
    star_mul,Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def records (d : ℝ) : Triple Bool Bool Bool :=
  .of fun i c => (√(prob d (if c then -1 else 1) / (1+1)) : ℂ) *
    twoDiag 1 (if c then -1 else 1) i.1 i.2

def rho (d : ℝ) := prob d 1 • bell 1 + prob d (-1) • bell (-1)

theorem reduced_records (hd : d ∈ Ioo (0:ℝ) 1) : reduced (records d) = rho d := by
  have hh (e : ℝ) (he : e = 1 ∨ e = -1) :
      (√(prob d e / (1+1)) : ℂ)^2 = (prob d e : ℂ) / (1+1) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (div_nonneg (prob_pos hd he).le (by norm_num))]
    push_cast
    rfl
  ext i j
  simp only [reduced,records,rho,bell,ket,vecMulVec_apply,vec,mul_apply,conjTranspose_apply,
    Matrix.add_apply,Matrix.smul_apply,Pi.star_apply,Complex.real_smul,of_apply,Fintype.sum_bool,
    Bool.false_eq_true,ite_true,ite_false,Complex.star_def,map_mul,Complex.conj_ofReal]
  push_cast
  linear_combination
    (twoDiag 1 1 i.1 i.2 * (starRingEnd ℂ) (twoDiag 1 1 j.1 j.2)) * hh 1 (.inl rfl) +
    (twoDiag 1 (-1) i.1 i.2 * (starRingEnd ℂ) (twoDiag 1 (-1) j.1 j.2)) * hh (-1) (.inr rfl)

theorem bell_trace (e : ℝ) (he : e = 1 ∨ e = -1) : (bell e).trace = 1 := by
  rcases he with rfl|rfl <;>
    norm_num [trace,diag_apply,bell,ket,vec,vecMulVec_apply,twoDiag,diagonal_apply,
      Fintype.sum_prod_type,one_apply,Complex.real_smul]

theorem records_unit (hd : d ∈ Ioo (0:ℝ) 1) : unitVec (records d) := by
  rw [unitVec,reduced_records hd,rho,trace_add,trace_smul,trace_smul,bell_trace 1 (.inl rfl),
    bell_trace (-1) (.inr rfl),← add_smul,probs,one_smul,Complex.one_re]

omit [DecidableEq A] [DecidableEq B] in
theorem trace_clip (e : ℝ) (S : Op A B) (T : Op (Bool × A) (Bool × B)) :
    (grouped (bell e) S * T).trace = (S * clip e T).trace := by
  simp only [trace,diag_apply,mul_apply,grouped,of_apply,clip,slot,LinearMap.coe_mk,
    AddHom.coe_mk,Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro f _
  simp [bell,ket,vec,vecMulVec_apply,twoDiag,Complex.real_smul]
  ring


theorem record_density (d : ℝ) (S : Op A B) :
    expect (grouped (rho d) S) = withRecord d (expect S) := by
  have hh : grouped (rho d) S = prob d 1 • grouped (bell 1) S +
      prob d (-1) • grouped (bell (-1)) S := by
    ext
    simp only [grouped,rho,of_apply,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
    ring
  rw [hh]
  apply LinearMap.ext
  intro T
  simp only [expect,withRecord,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,add_mul,smul_mul_assoc,trace_add,trace_smul,
    Complex.add_re,Complex.real_smul,Complex.re_ofReal_mul,trace_clip]

/-- Proposition 5.2 (16) on arbitrary bipartite density matrices. -/
theorem product_divergence (hd : d ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (1:ℝ) 2)
    (S : Op A B) (hs : S.PosSemidef) (ht : S.trace.re = 1) :
    divergence p (expect (grouped (rho d) S)) = divergence p (expect S) +
      prob d 1 * bits (witness p (radius d p) 1) +
      prob d (-1) * bits (witness p (radius d p) (-1)) := by
  rw [record_density,exact_divergence (expect_normal hs ht) hd hp,shift,add_assoc]

/-- Proposition 5.2 (17) with every finite-dimensional pure spectator. -/
theorem pure_increment (hd : d ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (1:ℝ) 2)
    (Y : Triple A B C) (hY : unitVec Y) :
    pureCost p (productVec (records d) Y) - pureCost p Y = curve d p := by
  rw [pureCost,pureCost,reduced_product,reduced_records hd,record_density]
  exact (spectator_value (pure_normal hY) hd hp).2

end Mregs
end
end Physical

section Instrument
/-! Diagonal comparison and the reverse triangle inequality at p/2. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype J]
  {p q : ℝ}

omit [Fintype I] in
theorem lp_sum (hp : 1 ≤ p) (f : I → J → ℝ) (hf : ∀ i j, 0 ≤ f i j) (s : Finset I) :
    (∑ j, (∑ i ∈ s, f i j)^p) ^ (1 / p) ≤ ∑ i ∈ s, (∑ j, (f i j)^p) ^ (1/p) := by
  classical
  have hp0 : 0 < p := by linarith
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne',Real.zero_rpow (by positivity : p⁻¹ ≠ 0)]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (Real.Lp_add_le_of_nonneg _ hp (fun j _ => hf i j)
      (fun j _ => Finset.sum_nonneg fun k _ => hf k j)).trans (add_le_add le_rfl ih)

theorem reverse_sum (hq : q ∈ Ioc (0:ℝ) 1) (z : I → J → ℝ) (hz : ∀ i j, 0 ≤ z i j) :
    ∑ j, (∑ i, z i j ^ q) ^ (1/q) ≤ (∑ i, (∑ j, z i j)^q) ^ (1/q) := by
  have h0 := hq.1
  have hh := lp_sum ((one_le_div h0).mpr hq.2) (fun i j => z i j ^ q)
    (fun i j => Real.rpow_nonneg (hz i j) _) Finset.univ
  have he (i j) : (z i j ^ q) ^ (1/q) = z i j := by
    rw [← Real.rpow_mul (hz i j),mul_one_div_cancel h0.ne',Real.rpow_one]
  simp only [he] at hh
  simp only [one_div,inv_inv] at hh
  have hx : 0 ≤ ∑ j, (∑ i, z i j ^ q) ^ q⁻¹ := Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hz j i) _) _
  have hm := Real.rpow_le_rpow (Real.rpow_nonneg hx q) hh (show 0 ≤ q⁻¹ by positivity)
  rw [← Real.rpow_mul hx,mul_inv_cancel₀ h0.ne',Real.rpow_one] at hm
  simpa only [one_div] using hm

theorem parseval [DecidableEq B] (V : Un B) (x : B → ℂ) :
    ∑ i, ‖corr (V.val.col i) x‖^2 = len2 x := by
  have he : corr (star V.val *ᵥ x) (star V.val *ᵥ x) = corr x x := by
    rw [corr_image,← star_eq_conjTranspose,star_star,(show V.val * star V.val = 1 from Unitary.coe_mul_star_self V),one_mulVec]
  rw [corr_self,corr_self,Complex.ofReal_inj] at he
  exact he

theorem column_expansion [DecidableEq B] (M : Matrix A B ℂ) (x : B → ℂ) :
    len2 (M *ᵥ x) = ∑ i, ‖corr ((posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary.val.col i) x‖^2 *
      (singular M i ^ 2) := by
  let h := (posSemidef_conjTranspose_mul_self M).isHermitian
  let U := h.eigenvectorUnitary
  have he : Mᴴ * M = spect U h.eigenvalues := by rw [spect_eq]; exact h.spectral_theorem
  apply Complex.ofReal_injective
  rw [← corr_self,corr_image]
  conv => lhs; rw [he]
  rw [spect,Matrix.sum_mulVec,corr,dotProduct_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hs : singular M i ^ 2 = h.eigenvalues i := by
    unfold singular h
    convert Real.sq_sqrt ((posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg i) using 1
    congr! 4
  rw [hs,Matrix.smul_mulVec,dotProduct_smul,proj,vecMulVec_mulVec,dotProduct_smul]
  change h.eigenvalues i • ((corr x (U.val.col i)) * (corr (U.val.col i) x)) = _
  rw [← corr_flip (U.val.col i) x,Complex.star_def,Complex.real_smul,Complex.ofReal_mul,
    Complex.sq_norm,Complex.normSq_eq_conj_mul_self,mul_comm]

theorem column_mass [DecidableEq B] (hp : p ∈ Ioc (1:ℝ) 2) (M : Matrix A B ℂ) (V : Un B) :
    mass p M ≤ ∑ i, len2 (M *ᵥ V.val.col i) ^ (p / 2) := by
  let U := (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary
  let w (i j : B) := ‖corr (U.val.col i) (V.val.col j)‖^2
  have h1 (W : Un B) (i) : len2 (W.val.col i) = 1 := by
    have hh : corr (W.val.col i) (W.val.col i) = (star W.val * W.val) i i := rfl
    rw [corr_self,Unitary.coe_star_mul_self,one_apply,ite_eq_left rfl,Complex.ofReal_eq_one] at hh
    exact hh
  have hw (i j) : 0 ≤ w i j := sq_nonneg _
  have hw1 (j) : ∑ i, w i j = 1 := (parseval U (V.val.col j)).trans (h1 V j)
  have hw2 (i) : ∑ j, w i j = 1 := by
    have he (j) : w i j = ‖corr (V.val.col j) (U.val.col i)‖^2 := by
      unfold w
      rw [← corr_flip,Complex.star_def,Complex.norm_conj]
    simp only [he,parseval,h1]
  have hb (i) : (singular M i ^ 2) ^ (p / 2) = singular M i ^ p := by
    rw [← Real.rpow_natCast_mul (singular_nonneg M i)]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hj (j : B) : ∑ i, w i j * singular M i ^ p ≤ len2 (M *ᵥ V.val.col j) ^ (p / 2) := by
    rw [column_expansion]
    have hc := (Real.concaveOn_rpow (by linarith [hp.1] : 0 ≤ p/2) (by linarith [hp.2])).le_map_sum
      (t := Finset.univ) (w := fun i => w i j) (p := fun i => singular M i ^ 2)
      (fun i _ => hw i j) (hw1 j) (fun i _ => sq_nonneg (singular M i))
    simp only [smul_eq_mul,hb] at hc
    exact hc
  have hz := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  rw [Finset.sum_comm] at hz
  simpa only [← Finset.sum_mul,hw2,one_mul,mass] using hz


theorem exact_columns [DecidableEq B] (p : ℝ) (M : Matrix A B ℂ) :
    ∃ V : Un B, mass p M = ∑ i, len2 (M *ᵥ V.val.col i) ^ (p/2) := by
  let U := (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary
  refine ⟨U,Finset.sum_congr rfl ?_⟩
  intro i _
  rw [column_expansion,Finset.sum_eq_single i]
  · have hh : corr (U.val.col i) (U.val.col i) = (star U.val * U.val) i i := rfl
    rw [Unitary.coe_star_mul_self,Matrix.one_apply,ite_eq_left rfl] at hh
    change singular M i ^ p = (‖corr (U.val.col i) (U.val.col i)‖ ^ 2 * singular M i ^ 2) ^ (p/2)
    rw [hh,norm_one,one_pow,one_mul,← Real.rpow_natCast_mul (singular_nonneg M i)]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  · intro j _ hj
    have h := (frame_unitary U).orth j i hj
    change ‖corr (U.val.col j) (U.val.col i)‖ ^ 2 * singular M j ^ 2 = 0
    simp [h]
  · simp

def Complete [DecidableEq A] (V : J → Matrix C A ℂ) : Prop := ∑ j, (V j)ᴴ * V j = 1

theorem length_total [DecidableEq A] {V : J → Matrix C A ℂ} (hV : Complete V) (x : A → ℂ) :
    ∑ j, len2 (V j *ᵥ x) = len2 x := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← corr_self,corr_image]
  simp only [corr,← dotProduct_sum,
    ← Matrix.sum_mulVec,show ∑ j, (V j)ᴴ * V j = 1 from hV,one_mulVec]

theorem sch_kraus [DecidableEq A] {V : J → Matrix C A ℂ} (hV : Complete V)
    (hp : p ∈ Ioc (1:ℝ) 2) (M : Matrix A B ℂ) :
    ∑ j, sch p (V j * M)^2 ≤ sch p M ^ 2 := by
  classical
  obtain ⟨U,hU⟩ := exact_columns p M
  have h0 : 0 < p := by linarith [hp.1]
  have he (N : Matrix C B ℂ) : sch p N ^ 2 = mass p N ^ (1 / (p/2)) := by
    rw [sch,← Real.rpow_mul_natCast (mass_nn _ _)]
    congr 1
    push_cast; ring
  let z (i : B) (j : J) := len2 (V j *ᵥ (M *ᵥ U.val.col i))
  have hq : p/2 ∈ Ioc (0:ℝ) 1 := ⟨by positivity,by linarith [hp.2]⟩
  have hh := reverse_sum hq z (fun _ _ => len2_nonneg _)
  have hc (i : B) : ∑ j, z i j = len2 (M *ᵥ U.val.col i) := length_total hV _
  simp only [hc,← hU] at hh
  refine (Finset.sum_le_sum (s := Finset.univ) ?_).trans (hh.trans_eq ?_)
  · intro j _
    rw [he]
    apply Real.rpow_le_rpow (mass_nn _ _) _ (by positivity)
    simpa only [z,Matrix.mulVec_mulVec] using column_mass hp (V j * M) U
  · rw [sch,← Real.rpow_mul_natCast (mass_nn _ _)]
    congr 1
    push_cast; ring

omit [Fintype I] in
theorem frame_star {u : I → A → ℂ} (hu : Frame u) : Frame (fun i => star (u i)) := by
  have he (i j) : corr (star (u i)) (star (u j)) = corr (u j) (u i) := by
    rw [corr,star_star,dotProduct_comm]; rfl
  exact ⟨fun i j h => by rw [he,hu.orth _ _ h.symm],fun i => by rw [he]; exact hu.norm i⟩

theorem sch_transpose (hp : 1 ≤ p) (M : Matrix A B ℂ) : sch p Mᵀ = sch p M := by
  obtain ⟨u,v,h⟩ := exists_expansion M
  have he : Expansion Mᵀ (singular M) (fun i => star (v i)) (fun i => star (u i)) := by
    refine ⟨h.pos,frame_star h.right,frame_star h.left,?_,?_⟩
    · intro i
      rw [amplitude,corr,star_star,dotProduct_transpose_mulVec,← corr,← amplitude,h.matchAmp]
    · apply reconstruct_of_entries
      intro i j
      rw [transpose_apply,expansion_entry h]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.star_apply,star_star]; ring
  rw [sch,mass_expansion hp he]
  rfl

end Mregs
end
end Instrument

section Channels
/-! Finite local instruments, arbitrary outcome grouping and changing dimensions. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D X Z I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Z] [Fintype I] [Fintype J] {p : ℝ}

def pushOp (K : Matrix Z X ℂ) : Matrix X X ℂ →ₗ[ℂ] Matrix Z Z ℂ where
  toFun T := K * T * Kᴴ
  map_add' T U := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' a T := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

omit [Fintype Z] in
theorem push_apply (K : Matrix Z X ℂ) (T : Matrix X X ℂ) :
    pushOp K T = K * T * Kᴴ := rfl

theorem push_psd (K : Matrix Z X ℂ) {T : Matrix X X ℂ} (h : T.PosSemidef) :
    (pushOp K T).PosSemidef := h.mul_mul_conjTranspose_same _

omit [Fintype Z] in
theorem push_scale (K : Matrix Z X ℂ) (w : ℝ) (T : Matrix X X ℂ) :
    pushOp K (w • T) = w • pushOp K T := by rw [push_apply,push_apply,Matrix.mul_smul,Matrix.smul_mul]

omit [Fintype Z] in
theorem push_rank (K : Matrix Z X ℂ) (x : X → ℂ) :
    pushOp K (vecMulVec x (star x)) = vecMulVec (K *ᵥ x) (star (K *ᵥ x)) := by
  rw [push_apply,mul_vecMulVec,vecMulVec_mul,star_mulVec]

theorem push_trace [DecidableEq X] {K : J → Matrix Z X ℂ} (hk : Complete K) (T : Matrix X X ℂ) :
    ∑ j, (pushOp (K j) T).trace = T.trace := by
  simp only [push_apply,trace_mul_cycle (K _) T _,← Matrix.trace_sum,← Finset.sum_mul,
    show ∑ j, (K j)ᴴ * K j = 1 from hk,one_mul]

def leftAct [DecidableEq B] (V : Matrix C A ℂ) : Matrix (C × B) (A × B) ℂ := tens V 1
def rightAct [DecidableEq A] (V : Matrix D B ℂ) : Matrix (A × D) (A × B) ℂ := tens 1 V

omit [Fintype C] in
theorem left_vector [DecidableEq B] (V : Matrix C A ℂ) (M : Matrix A B ℂ) :
    (leftAct V) *ᵥ vec M = vec (V * M) := by
  funext i
  simp [mulVec,dotProduct,Fintype.sum_prod_type,leftAct,tens,vec,one_apply,mul_apply]

omit [Fintype D] in
theorem right_vector [DecidableEq A] (V : Matrix D B ℂ) (M : Matrix A B ℂ) :
    (rightAct V) *ᵥ vec M = vec (M * Vᵀ) := by
  funext i
  simp [mulVec,dotProduct,Fintype.sum_prod_type,rightAct,tens,vec,one_apply,mul_apply,mul_comm]

omit [Fintype A] [Fintype C] in
theorem tens_mul {L R : Type} (M : Matrix A B ℂ) (N : Matrix C D ℂ)
    (P : Matrix B L ℂ) (Q : Matrix D R ℂ) :
    tens M N * tens P Q = tens (M*P) (N*Q) := by
  ext
  simp only [tens,of_apply,mul_apply,Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem tens_star (M : Matrix A B ℂ) (N : Matrix C D ℂ) :
    (tens M N)ᴴ = tens Mᴴ Nᴴ := by
  ext; simp [tens]

omit [Fintype A] [Fintype B] in
theorem tens_id [DecidableEq A] [DecidableEq B] :
    tens (1 : Matrix A A ℂ) (1 : Matrix B B ℂ) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [tens,one_apply]
  split_ifs <;> simp_all

omit [Fintype A] in
theorem left_complete [DecidableEq A] (B : Type) [Fintype B] [DecidableEq B]
    {V : J → Matrix C A ℂ} (h : Complete V) :
    Complete (fun j => leftAct (B := B) (V j)) := by
  have hh : ∀ (W : J → Matrix A A ℂ), ∑ j, tens (W j) (1 : Matrix B B ℂ) = tens (∑ j, W j) 1 := by
    intro W; ext; simp [tens,Matrix.sum_apply,Finset.sum_mul]
  simp only [Complete,leftAct,tens_star,tens_mul,conjTranspose_one,one_mul,hh,
    show ∑ j, (V j)ᴴ * V j = 1 from h,tens_id]

omit [Fintype B] in
theorem right_complete [DecidableEq B] (A : Type) [Fintype A] [DecidableEq A]
    {V : J → Matrix D B ℂ} (h : Complete V) :
    Complete (fun j => rightAct (A := A) (V j)) := by
  have hh : ∀ (W : J → Matrix B B ℂ), ∑ j, tens (1 : Matrix A A ℂ) (W j) = tens 1 (∑ j, W j) := by
    intro W; ext; simp [tens,Matrix.sum_apply,Finset.mul_sum]
  simp only [Complete,rightAct,tens_star,tens_mul,conjTranspose_one,one_mul,hh,
    show ∑ j, (V j)ᴴ * V j = 1 from h,tens_id]


theorem cost_push {K : J → Matrix (C × D) (A × B) ℂ}
    (hK : ∀ M : Matrix A B ℂ, ∑ j, cost p (pushOp (K j) (ket M)) ≤ sch p M ^ 2)
    {T : Op A B} (h : T.PosSemidef) : ∑ j, cost p (pushOp (K j) T) ≤ cost p T := by
  apply le_cost h
  intro a ha
  clear h
  induction ha with
  | empty =>
    apply Finset.sum_nonpos
    intro j _
    rw [map_zero]
    exact cost_le .empty
  | pure M => exact hK M
  | @join T U a b ht hu ih ig =>
    apply le_trans _ (add_le_add ih ig)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      rw [map_add]
      exact cost_add p (push_psd _ (paid_psd ht)) (push_psd _ (paid_psd hu))
  | @weight T a w hw ht ih =>
    apply le_trans _ (mul_le_mul_of_nonneg_left ih hw)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [push_scale]
      exact cost_scale_le p (push_psd _ (paid_psd ht)) hw

theorem cost_left [DecidableEq A] [DecidableEq B] (hp : p ∈ Ioc (1:ℝ) 2)
    {V : J → Matrix C A ℂ} (hV : Complete V) {T : Op A B} (h : T.PosSemidef) :
    ∑ j, cost p (pushOp (leftAct (V j)) T) ≤ cost p T := by
  apply cost_push _ h
  intro M
  apply le_trans _ (sch_kraus hV hp M)
  apply Finset.sum_le_sum
  intro j _
  rw [ket,push_rank,left_vector]
  exact cost_le (.pure _)

theorem cost_right [DecidableEq A] [DecidableEq B] (hp : p ∈ Ioc (1:ℝ) 2)
    {V : J → Matrix D B ℂ} (hV : Complete V) {T : Op A B} (h : T.PosSemidef) :
    ∑ j, cost p (pushOp (rightAct (V j)) T) ≤ cost p T := by
  apply cost_push _ h
  intro M
  have hh := sch_kraus hV hp Mᵀ
  rw [sch_transpose hp.1.le] at hh
  apply le_trans _ hh
  apply Finset.sum_le_sum
  intro j _
  rw [ket,push_rank,right_vector,← sch_transpose hp.1.le,transpose_mul,transpose_transpose]
  exact cost_le (.pure _)

omit [Fintype I] in
theorem cost_sum (p : ℝ) (s : Finset I) (T : I → Op A B) (h : ∀ i, (T i).PosSemidef) :
    cost p (∑ i ∈ s, T i) ≤ ∑ i ∈ s, cost p (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact cost_le .empty
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (cost_add p (h i) (posSemidef_sum s (fun j _ => h j))).trans (add_le_add le_rfl ih)

theorem grouped_outcomes [DecidableEq I] (label : J → I) {T : J → Op A B}
    (h : ∀ j, (T j).PosSemidef) (p : ℝ) :
    ∑ i, cost p (∑ j, if label j = i then T j else 0) ≤ ∑ j, cost p (T j) := by
  apply le_trans (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => cost_sum p Finset.univ (fun j => if label j = i then T j else 0)
      (fun j => by split; exact h j; exact .zero)))
  have hz : cost p (0 : Op A B) = 0 := le_antisymm (cost_le .empty) (cost_nn p .zero)
  rw [Finset.sum_comm]
  simp only [apply_ite (cost p),hz,Finset.sum_ite_eq,Finset.mem_univ,ite_true,le_refl]

end Mregs
end
end Channels

section Products
/-! Products of comparison measurements. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {p : ℝ} {R T : Op A B} {S U : Op C D}

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem trace_grouped (R : Op A B) (S : Op C D) :
    (grouped R S).trace = R.trace * S.trace := by
  simp only [trace,diag_apply,grouped,of_apply,Fintype.sum_prod_type,Finset.sum_mul_sum]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem grouped_mul (R T : Op A B) (S U : Op C D) :
    grouped R S * grouped T U = grouped (R*T) (S*U) := by
  ext
  simp only [grouped,of_apply,mul_apply,Fintype.sum_prod_type,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem grouped_one :
    grouped (1 : Op A B) (1 : Op C D) = 1 := by
  ext ⟨⟨i,j⟩,⟨k,l⟩⟩ ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [grouped,one_apply,mul_ite]
  split_ifs <;> simp_all

omit [DecidableEq A] [DecidableEq B] in
theorem trace_real (h : R.PosSemidef) : R.trace = (R.trace.re : ℂ) := by
  exact Complex.ext rfl (Complex.nonneg_iff.mp h.trace_nonneg).2.symm

omit [DecidableEq A] [DecidableEq B] in
theorem trace_pair_real (h : R.PosSemidef) (g : T.PosSemidef) :
    (R*T).trace = ((R*T).trace.re : ℂ) := by
  classical
  obtain ⟨K,hk⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp g.nonneg
  rw [hk,← mul_assoc,trace_mul_cycle,star_eq_conjTranspose]
  exact trace_real (h.mul_mul_conjTranspose_same K)

theorem expect_grouped (hR : R.PosSemidef) (hS : S.PosSemidef)
    (hT : T.PosSemidef) (hU : U.PosSemidef) :
    expect (grouped R S) (grouped T U) = expect R T * expect S U := by
  change (grouped R S * grouped T U).trace.re = _
  rw [grouped_mul,trace_grouped,trace_pair_real hR hT,trace_pair_real hS hU,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  rfl

structure State (R : Op A B) : Prop where
  ps : R.PosSemidef
  tr : R.trace.re = 1

omit [DecidableEq A] [DecidableEq B] in
theorem state_trace (h : State R) : R.trace = 1 := by
  rw [trace_real h.ps,h.tr,Complex.ofReal_one]

theorem state_normal (h : State R) : Normal (expect R) := expect_normal h.ps h.tr

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem state_product (h : State R) (g : State S) : State (grouped R S) :=
  ⟨grouped_psd h.ps g.ps,by rw [trace_grouped,state_trace h,state_trace g,mul_one,Complex.one_re]⟩

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] in
theorem grouped_sums {I J : Type} [Fintype I] [Fintype J] (R : I → Op A B) (S : J → Op C D) :
    ∑ ij : I × J, grouped (R ij.1) (S ij.2) = grouped (∑ i, R i) (∑ j, S j) := by
  ext
  simp only [grouped,of_apply,Matrix.sum_apply,Finset.sum_mul_sum,Fintype.sum_prod_type]

def pairTest (m : Measurement A B) (n : Measurement C D) : Measurement (A × C) (B × D) where
  I := m.I × n.I
  E i := grouped (m.E i.1) (n.E i.2)
  t i := m.t i.1 * n.t i.2
  ps i := grouped_psd (m.ps _) (n.ps _)
  nn i := mul_nonneg (m.nn _) (n.nn _)
  total := by rw [grouped_sums,m.total,n.total,grouped_one]

theorem pair_candidate (m : Measurement A B) (n : Measurement C D) :
    candidate (pairTest m n) = grouped (candidate m) (candidate n) := by
  rw [candidate,candidate,candidate,← grouped_sums]
  apply Finset.sum_congr rfl
  intro i _
  ext
  simp only [pairTest,grouped,of_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul]
  ring


theorem pair_valid (hp : 1 ≤ p) (hR : State R) (hS : State S)
    {m : Measurement A B} {n : Measurement C D}
    (hm : allowed p (expect R) m) (hn : allowed p (expect S) n) :
    allowed p (expect (grouped R S)) (pairTest m n) := by
  constructor
  · rw [pair_candidate]
    exact grouped_ball hp hm.1 hn.1
  · rintro ⟨i,j⟩ h
    change expect _ (grouped (m.E i) (n.E j)) = 0
    rw [expect_grouped hR.ps hS.ps (m.ps _) (n.ps _)]
    change m.t i * n.t j = 0 at h
    exact mul_eq_zero.mpr ((mul_eq_zero.mp h).imp (hm.2 i) (hn.2 j))

theorem pair_score (hR : State R) (hS : State S) {m : Measurement A B} {n : Measurement C D}
    (hm : covers (expect R) m) (hn : covers (expect S) n) :
    score (expect (grouped R S)) (pairTest m n) = score (expect R) m + score (expect S) n := by
  have hterm (i : m.I) (j : n.I) :
      expect (grouped R S) (grouped (m.E i) (n.E j)) * bits (m.t i * n.t j) =
      (expect R (m.E i) * bits (m.t i)) * expect S (n.E j) +
      expect R (m.E i) * (expect S (n.E j) * bits (n.t j)) := by
    rw [expect_grouped hR.ps hS.ps (m.ps _) (n.ps _)]
    by_cases hi : m.t i = 0
    · simp [hm i hi]
    by_cases hj : n.t j = 0
    · simp [hn j hj]
    rw [bits,bits,bits,Real.log_mul hi hj]
    ring
  unfold score
  erw [Fintype.sum_prod_type (α₁ := m.I) (α₂ := n.I)]
  simp only [pairTest,hterm,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    prob_total (state_normal hR),prob_total (state_normal hS),one_mul,mul_one,neg_add]

theorem marginal_subadd (hp : p ∈ Ioc (1:ℝ) 2) (hR : State R) (hS : State S) :
    marginal p (expect (grouped R S)) ≤ marginal p (expect R) + marginal p (expect S) := by
  rw [marginal_eq,marginal_eq,marginal_eq,spectral_reduction (state_normal (state_product hR hS)) hp,
    spectral_reduction (state_normal hR) hp,spectral_reduction (state_normal hS) hp]
  apply sub_le_iff_le_add.mp
  apply le_cross
  intro m hm
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  apply le_cross
  intro n hn
  have he := cross_le hp (state_normal (state_product hR hS)) (pair_valid hp.1.le hR hS hm hn)
  rw [pair_score hR hS hm.2 hn.2] at he
  linarith

end Mregs
end
end Products

section Mixing
/-! Direct concavity and entropy of mixing bounds for the expression in (7). -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {p a b : ℝ} {ρ σ : Obs A B} {T U : Op A B}

theorem marginal_cross (hp : p ∈ Ioc (1:ℝ) 2) (hρ : Normal ρ) :
    marginal p ρ = cross p ρ := (marginal_eq p ρ).trans (spectral_reduction hρ hp)

omit [DecidableEq A] [DecidableEq B] in
theorem mixed_ball (h : Ball p T) (g : Ball p U) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    Ball p (a • T + b • U) := by
  refine ⟨(h.1.smul ha).add (g.1.smul hb),?_⟩
  apply (cost_add p (h.1.smul ha) (g.1.smul hb)).trans
  rw [cost_scale p h.1 ha,cost_scale p g.1 hb]
  exact (add_le_add (mul_le_of_le_one_right ha h.2) (mul_le_of_le_one_right hb g.2)).trans he.le

omit [Fintype A] [Fintype B] in
theorem normal_mix (h : Normal ρ) (g : Normal σ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    Normal (a • ρ + b • σ) := by
  constructor
  · intro T hT
    exact add_nonneg (mul_nonneg ha (h.pos _ hT)) (mul_nonneg hb (g.pos _ hT))
  · simp [h.unit,g.unit,he]

omit [Fintype A] [Fintype B] in
theorem score_mix (ρ σ : Obs A B) (m : Measurement A B) (a b : ℝ) :
    score (a • ρ + b • σ) m = a * score ρ m + b * score σ m := by
  simp only [score,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,add_mul,
    mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,mul_neg,neg_add]

theorem cross_concave (hp : p ∈ Ioc (1:ℝ) 2) (h : Normal ρ) (g : Normal σ)
    (ha : 0 < a) (hb : 0 < b) :
    a * cross p ρ + b * cross p σ ≤ cross p (a • ρ + b • σ) := by
  apply le_cross
  intro m hm
  have hz (i : m.I) (hi : m.t i = 0) : ρ (m.E i) = 0 ∧ σ (m.E i) = 0 := by
    have h0 : a * ρ (m.E i) + b * σ (m.E i) = 0 := hm.2 i hi
    have hh := h.pos _ (m.ps i)
    have hg := g.pos _ (m.ps i)
    exact ⟨(mul_eq_zero.mp (by linarith [mul_nonneg ha.le hh, mul_nonneg hb.le hg] :
        a * ρ (m.E i) = 0)).resolve_left ha.ne',
      (mul_eq_zero.mp (by linarith [mul_nonneg ha.le hh, mul_nonneg hb.le hg] :
        b * σ (m.E i) = 0)).resolve_left hb.ne'⟩
  rw [score_mix]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (cross_le hp h ⟨hm.1,fun i hi => (hz i hi).1⟩) ha.le)
    (mul_le_mul_of_nonneg_left (cross_le hp g ⟨hm.1,fun i hi => (hz i hi).2⟩) hb.le)

def scaleTest (ha : 0 < a) (m : Measurement A B) : Measurement A B :=
  {m with t := fun i => a * m.t i,nn := fun i => mul_nonneg ha.le (m.nn i)}

omit [Fintype A] [Fintype B] in
theorem scale_score (h : Normal ρ) {m : Measurement A B} (hm : covers ρ m) (ha : 0 < a) :
    score ρ (scaleTest ha m) = score ρ m - bits a := by
  simp only [score,scaleTest,score_factor ha (hm _),Finset.sum_add_distrib,
    ← Finset.sum_mul]
  erw [prob_total h m]
  ring_nf; rfl

theorem sharp_scale (h : Normal ρ) {m n : Measurement A B} (hm : covers ρ m) (hn : Sharp n)
    (ha : 0 < a) (ht : (candidate n - a • candidate m).PosSemidef) :
    covers ρ n ∧ score ρ n ≤ score ρ m - bits a := by
  have hc : covers ρ (scaleTest ha m) :=
    fun i hi => hm i ((mul_eq_zero.mp hi).resolve_left ha.ne')
  have hs : candidate (scaleTest ha m) = a • candidate m := by
    simp only [candidate,scaleTest,mul_smul,Finset.smul_sum]
    rfl
  rw [← hs] at ht
  rw [← scale_score h hm ha]
  exact ⟨sharp_covers h ht hn hc,sharp_score h ht hn hc⟩


theorem cross_mixing (hp : p ∈ Ioc (1:ℝ) 2) (h : Normal ρ) (g : Normal σ)
    (ha : 0 < a) (hb : 0 < b) (he : a+b=1) :
    cross p (a • ρ + b • σ) ≤ a * (cross p ρ - bits a) + b * (cross p σ - bits b) := by
  rw [← sub_le_iff_le_add,← div_le_iff₀' ha,le_sub_iff_add_le]
  apply le_cross
  intro m hm
  rw [← le_sub_iff_add_le,div_le_iff₀' ha,sub_le_iff_le_add',← sub_le_iff_le_add,
    ← div_le_iff₀' hb,le_sub_iff_add_le]
  apply le_cross
  intro n hn
  have hT := mixed_ball hm.1 hn.1 ha.le hb.le he
  obtain ⟨l,hl,ht⟩ := sharp_exists hT.1
  have h1 := sharp_scale h hm.2 hl ha (by rw [ht,add_sub_cancel_left]; exact hn.1.1.smul hb.le)
  have h2 := sharp_scale g hn.2 hl hb (by rw [ht,add_sub_cancel_right]; exact hm.1.1.smul ha.le)
  have hc : covers (a • ρ + b • σ) l := by
    intro i hi
    simp [h1.1 i hi,h2.1 i hi]
  have hh := cross_le hp (normal_mix h g ha.le hb.le he) ⟨ht.symm ▸ hT,hc⟩
  rw [score_mix] at hh
  rw [← le_sub_iff_add_le,div_le_iff₀' hb,sub_le_iff_le_add']
  exact hh.trans <| add_le_add (mul_le_mul_of_nonneg_left h1.2 ha.le)
    (mul_le_mul_of_nonneg_left h2.2 hb.le)

end Mregs
end
end Mixing

section Ratios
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
end
end Ratios

section Quadratic
/-! A sum of weighted squares proves contraction of the resolvent quantity.
No strict positivity or invertibility assumption is required. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {R T X : Matrix I I ℂ} {a : ℝ}

def quad (T : Matrix I I ℂ) (U V : Matrix J I ℂ) : ℝ := (U*T*Vᴴ).trace.re

theorem quad_sym (h : T.PosSemidef) (U V : Matrix J I ℂ) : quad T U V = quad T V U := by
  have he := congrArg Complex.re (trace_conjTranspose (U*T*Vᴴ))
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h.isHermitian.eq,
    ← Matrix.mul_assoc] at he
  exact he.symm

theorem quad_le (h : T.PosSemidef) (U V : Matrix J I ℂ) :
    2 * quad T U V ≤ quad T U U + quad T V V := by
  have hh := (Complex.nonneg_iff.mp (h.mul_mul_conjTranspose_same (U-V)).trace_nonneg).1
  rw [Matrix.sub_mul,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re] at hh
  change 0 ≤ quad T U U - quad T U V - (quad T V U - quad T V V) at hh
  rw [quad_sym h V U] at hh
  linarith

def energy (R T : Matrix I I ℂ) (a : ℝ) (X : Matrix I I ℂ) :=
  quad T X X + a * quad R Xᴴ Xᴴ

theorem quad_push (T : Matrix I I ℂ) (K : Matrix J I ℂ) (Y : Matrix J J ℂ) :
    quad T (Y*K) (Y*K) = quad (pushOp K T) Y Y := by
  simp only [quad,push_apply,conjTranspose_mul,Matrix.mul_assoc]

theorem quad_total [DecidableEq I] {K : L → Matrix J I ℂ} (hK : Complete K)
    (T W : Matrix I I ℂ) : ∑ i, quad T (K i * W) (K i * W) = quad T W W := by
  have hh := congrArg Complex.re (push_trace hK (W*T*Wᴴ))
  simp only [quad,push_apply,conjTranspose_mul,Matrix.mul_assoc,Complex.re_sum] at hh ⊢
  exact hh

theorem dual_eq (hR : R.PosSemidef) (hT : T.PosSemidef)
    (hX : X*T + a • (R*X) = R) (K : Matrix J I ℂ) (Y : Matrix J J ℂ) :
    quad T (Y*K) (K*X) + a * quad R (K*Xᴴ) (Yᴴ*K) = (pushOp K R * Y).trace.re := by
  have hh := congrArg Matrix.conjTranspose hX
  rw [conjTranspose_add,conjTranspose_smul,conjTranspose_mul,conjTranspose_mul,
    hR.isHermitian.eq,hT.isHermitian.eq,star_trivial] at hh
  have he := congrArg (fun Z => (pushOp K Z * Y).trace.re) hh
  simp only [map_add,push_scale,Matrix.add_mul,smul_mul_assoc,trace_add,trace_smul,Complex.real_smul,
    Complex.add_re,Complex.re_ofReal_mul] at he
  rw [← he,quad,quad,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,push_apply,push_apply]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Y]
  simp only [Matrix.mul_assoc]

theorem energy_eq [DecidableEq I] (hR : R.PosSemidef) (hT : T.PosSemidef)
    (hX : X*T + a • (R*X) = R) : energy R T a X = (R * X).trace.re := by
  simpa only [push_apply,energy,one_mul,mul_one,conjTranspose_one] using
    dual_eq hR hT hX (1 : Matrix I I ℂ) X

theorem channel_contraction [DecidableEq I] {K : L → Matrix J I ℂ} (hK : Complete K)
    (ha : 0 < a) (hR : R.PosSemidef) (hT : T.PosSemidef) (hX : X*T + a • (R*X) = R)
    (Y : L → Matrix J J ℂ) :
    2 * ∑ i, (pushOp (K i) R * Y i).trace.re ≤ (R*X).trace.re +
      ∑ i, energy (pushOp (K i) R) (pushOp (K i) T) a (Y i) := by
  have hi (i) : 2 * (pushOp (K i) R * Y i).trace.re ≤
      quad T (K i * X) (K i * X) + a * quad R (K i * Xᴴ) (K i * Xᴴ) +
      energy (pushOp (K i) R) (pushOp (K i) T) a (Y i) := by
    have ht := quad_le hT (Y i * K i) (K i * X)
    have hr := quad_le hR (K i * Xᴴ) ((Y i)ᴴ * K i)
    rw [quad_push] at ht hr
    rw [← dual_eq hR hT hX,energy]
    linarith only [ht,mul_le_mul_of_nonneg_left hr ha.le]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    quad_total hK,quad_total hK,← energy,energy_eq hR hT hX] at hs
  exact hs

end Mregs
end
end Quadratic

section Processing
/-! Finite data processing with an arbitrary classical output flag.
Several Kraus operators may contribute to the same flag. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq J] {K : I → Matrix (C × D) (A × B) ℂ} {R T : Op A B}
  (f : I → J)

def output (K : I → Matrix (C × D) (A × B) ℂ) (R : Op A B) (j : J) :=
  ∑ i : I with f i = j, pushOp (K i) R

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [Fintype J] in
theorem output_ps (h : R.PosSemidef) (j : J) : (output f K R j).PosSemidef :=
  posSemidef_sum _ fun _i _ => push_psd _ h

omit [DecidableEq C] [DecidableEq D] in
theorem output_tr (hK : Complete K) (R : Op A B) :
    ∑ j, (output f K R j).trace.re = R.trace.re := by
  simp only [output,trace_sum,Finset.sum_fiberwise,← Complex.re_sum,push_trace hK]

def pullTest (hK : Complete K) (n : J → Measurement C D) : Measurement A B where
  I := Σ j, (n j).I
  E u := ∑ i : I with f i = u.1, (K i)ᴴ * (n u.1).E u.2 * K i
  t u := (n u.1).t u.2
  ps u := posSemidef_sum _ fun i _ => ((n u.1).ps u.2).conjTranspose_mul_mul_same (K i)
  nn u := (n u.1).nn u.2
  total := by
    rw [Fintype.sum_sigma]
    refine Eq.trans (Finset.sum_congr rfl (g := fun j => ∑ i : I with f i = j, (K i)ᴴ * K i)
      (fun j _ => ?_)) ?_
    · change (∑ y : (n j).I, ∑ i : I with f i = j, (K i)ᴴ * (n j).E y * K i) = _
      rw [Finset.sum_comm]
      simp only [← Matrix.sum_mul,← Matrix.mul_sum,(n j).total,Matrix.mul_one]
    · rw [Finset.sum_fiberwise]; exact hK

theorem pull_prob (hK : Complete K) (R : Op A B) (n : J → Measurement C D) (j : J) (k : (n j).I) :
    expect R ((pullTest f hK n).E ⟨j,k⟩) = expect (output f K R j) ((n j).E k) := by
  change (R * ∑ i : I with f i = j, (K i)ᴴ * (n j).E k * K i).trace.re =
    (output f K R j * (n j).E k).trace.re
  simp only [output,push_apply,Finset.mul_sum,Finset.sum_mul,trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ (K i)]
  simp only [Matrix.mul_assoc]

theorem pull_score (hK : Complete K) (R : Op A B) (n : J → Measurement C D) :
    score (expect R) (pullTest f hK n) = ∑ j, score (expect (output f K R j)) (n j) := by
  unfold score
  erw [Fintype.sum_sigma (α := fun j => (n j).I)]
  simp only [pull_prob,Finset.sum_neg_distrib]
  rfl

theorem pull_resolv (hK : Complete K) (R : Op A B) (n : J → Measurement C D) (a : ℝ) :
    expect R (resolv (pullTest f hK n) a) =
      ∑ j, expect (output f K R j) (resolv (n j) a) := by
  rw [resolv,map_sum]
  erw [Fintype.sum_sigma (α := fun j => (n j).I)]
  simp only [map_smul,smul_eq_mul,pull_prob,resolv,map_sum]
  rfl

omit [DecidableEq C] [DecidableEq D] in
theorem flag_bound (hK : Complete K) {a : ℝ} (ha : 0 < a) (hR : R.PosSemidef)
    (hT : T.PosSemidef) {X : Op A B} (hX : X*T + a • (R*X) = R) (Y : J → Op C D) :
    2 * ∑ j, (output f K R j * Y j).trace.re ≤ (R*X).trace.re +
      ∑ j, energy (output f K R j) (output f K T j) a (Y j) := by
  have aux (g : I → J → ℝ) : ∑ j, ∑ i : I with f i = j, g i j = ∑ i, g i (f i) := by
    rw [← Finset.sum_fiberwise Finset.univ f (fun i => g i (f i))]
    apply Finset.sum_congr rfl
    exact fun j _ => Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have h := channel_contraction hK ha hR hT hX (fun i => Y (f i))
  simp only [output,energy,quad,Finset.mul_sum,Finset.sum_mul,trace_sum,Complex.re_sum,
    Finset.sum_add_distrib] at h ⊢
  rw [aux (fun i j => 2 * (pushOp (K i) R * Y j).trace.re),
    aux (fun i j => (Y j * pushOp (K i) T * (Y j)ᴴ).trace.re),
    aux (fun i j => a * ((Y j)ᴴ * pushOp (K i) R * (Y j)ᴴᴴ).trace.re)]
  exact h


/-- Data processing with the flag retained, for all finite Kraus families.
The comparison matrices may be rank deficient and need not have trace one. -/
theorem data_processing (hK : Complete K) (s : Spectrum A B) (hs : State (density s))
    {m : Measurement A B} (hm : Sharp m) (hc : covers (expect (density s)) m)
    (u : J → Spectrum C D) (n : J → Measurement C D) (hn : ∀ j, Sharp (n j))
    (hr : ∀ j, output f K (density s) j = density (u j))
    (ht : ∀ j, output f K (candidate m) j = candidate (n j)) :
    (∀ j, covers (expect (density (u j))) (n j)) ∧
    ∑ j, (score (expect (density (u j))) (n j) - shannon (u j).r) ≤
      score (expect (density s)) m - shannon s.r := by
  let z j := ratioTest (u j) (n j)
  have hT : (candidate m).PosSemidef :=
    posSemidef_sum _ fun i _ => (m.ps i).smul (m.nn i)
  have hb (a : ℝ) (ha : 0 < a) :
      expect (density s) (resolv (pullTest f hK z) a) ≤
      expect (density s) (resolv (ratioTest s m) a) := by
    have he := flag_bound f hK ha hs.ps hT (solve_equation s ha hm)
      (fun j => optimizer (u j) (n j) a)
    have hy (j) : energy (density (u j)) (candidate (n j)) a (optimizer (u j) (n j) a) =
        (density (u j) * optimizer (u j) (n j) a).trace.re := by
      have hh := output_ps f (K := K) hT j
      rw [ht] at hh
      exact energy_eq (density_ps _) hh (solve_equation _ ha (hn j))
    simp only [hr,ht,hy] at he
    rw [pull_resolv]
    simp only [hr,z,optimize_value]
    change ∑ j, (density (u j) * optimizer (u j) (n j) a).trace.re ≤
      (density s * optimizer s m a).trace.re
    linarith only [he]
  obtain ⟨hc',hle⟩ := score_of_resolv (state_normal hs) ((ratio_covers s).mpr hc) hb
  have hout (j) : covers (expect (density (u j))) (n j) := by
    apply (ratio_covers _).mp
    intro k hk
    rw [← hr,← pull_prob f hK (density s) z]
    exact hc' ⟨j,k⟩ hk
  refine ⟨hout,?_⟩
  rw [pull_score,ratio_score s hc] at hle
  simpa only [hr,z,ratio_score _ (hout _)] using hle

end Mregs
end
end Processing

section Normalize
/-! Normalizing the conditional comparison operators. The correction in each
branch is the tangent lower bound on w log(w/q), including w = 0. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq J] {K : I → Matrix (C × D) (A × B) ℂ} {R T : Op A B}
  {p w : ℝ} {s : Spectrum A B} {n : Measurement A B}

theorem expect_scale (w : ℝ) (R : Op A B) : expect (w • R) = w • expect R := by
  ext T
  change ((w • R)*T).trace.re = w * (R*T).trace.re
  rw [smul_mul_assoc,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]

theorem entropy_formula (h : State (density s)) : entropy (expect (density s)) = shannon s.r := by
  rw [entropy,show (1:ℝ)+1 = 2 by norm_num]
  exact entropy_spectral _ _ s.nn ((spect_trace _ _).symm.trans h.tr)

theorem entropy_scale (hR : State R) (hw : 0 ≤ w) (he : density s = w • R) :
    shannon s.r = w * entropy (expect R) - w * bits w := by
  have ht : ∑ i, s.r i = w := by
    rw [← spect_trace s.U,← density,he,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
      hR.tr,mul_one]
  rcases hw.eq_or_lt with h|hw
  · have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => s.nn i)).mp (ht.trans h.symm)
    simp [shannon,fun i => hh i (Finset.mem_univ i),← h]
  let t : Spectrum A B := ⟨s.U,fun i => w⁻¹ * s.r i,
    fun i => mul_nonneg (inv_nonneg.mpr hw.le) (s.nn i)⟩
  have hh : density t = R := by
    have ht' : density t = w⁻¹ • density s := by
      simp only [density,t,spect,mul_smul,Finset.smul_sum]
    rw [ht',he,inv_smul_smul₀ hw.ne']
  have hu := entropy_formula (s := t) (hh.symm ▸ hR)
  rw [hh] at hu
  have ht' : ∑ i, t.r i = 1 := (spect_trace _ _).symm.trans (by rw [← density,hh,hR.tr])
  have hterm (i) : s.r i * bits (s.r i) =
      w * (t.r i * bits w + t.r i * bits (t.r i)) := by
    have he' : s.r i = w * t.r i := (mul_inv_cancel_left₀ hw.ne' _).symm
    rw [he',mul_assoc,score_factor hw (fun h => h)]
  rw [hu,shannon,shannon]
  simp only [hterm,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,ht',one_mul]
  ring

theorem positive_price (hp : p ∈ Ioc (1:ℝ) 2) (hR : State R)
    (hn : covers (expect R) n) : 0 < cost p (candidate n) := by
  have h := state_normal hR
  have hps : (candidate n).PosSemidef := posSemidef_sum _ fun i _ => (n.ps i).smul (n.nn i)
  apply lt_of_lt_of_le _ ((expect_bound h hps).trans (cost_trace hp hps))
  rw [candidate,map_sum]
  by_contra! hh
  have ht (i) (_ : i ∈ Finset.univ) := h.pos _ ((n.ps i).smul (n.nn i))
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg ht).mp (le_antisymm hh (Finset.sum_nonneg ht))
  have hz (i) (_ : i ∈ Finset.univ) : expect R (n.E i) = 0 := by
    have hi := h0 i (Finset.mem_univ i)
    rw [map_smul,smul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).elim (hn i) id
  linarith only [Finset.sum_eq_zero hz,prob_total h n]

theorem branch_bound (hp : p ∈ Ioc (1:ℝ) 2) (hR : State R) (hw : 0 ≤ w)
    (he : density s = w • R) (hc : covers (expect (density s)) n) :
    w * divergence p (expect R) + (w - cost p (candidate n)) / log 2 ≤
      score (expect (density s)) n - shannon s.r := by
  have hps : (candidate n).PosSemidef := posSemidef_sum _ fun i _ => (n.ps i).smul (n.nn i)
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hh : score (expect (density s)) n = w * score (expect R) n := by
    simp only [he,expect_scale,score,LinearMap.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,mul_neg]
  rw [hh,entropy_scale hR hw he]
  rcases hw.eq_or_lt with h|hw
  · rw [← h,zero_mul,zero_mul,zero_mul,zero_mul,sub_zero,sub_zero,zero_add]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (cost_nn p hps)) hl.le
  have hc' : covers (expect R) n := by
    intro i hi
    have hh' := hc i hi
    rw [he,expect_scale,LinearMap.smul_apply,smul_eq_mul] at hh'
    exact (mul_eq_zero.mp hh').resolve_left hw.ne'
  let q := cost p (candidate n)
  have hq : 0 < q := positive_price hp hR hc'
  have hqi := inv_pos.mpr hq
  have hq' : allowed p (expect R) (scaleTest hqi n) := by
    refine ⟨?_,fun i hi => hc' i ((mul_eq_zero.mp hi).resolve_left hqi.ne')⟩
    have he' : candidate (scaleTest hqi n) = q⁻¹ • candidate n := by
      simp only [candidate,scaleTest,mul_smul,Finset.smul_sum]
      rfl
    rw [he']
    refine ⟨hps.smul hqi.le,?_⟩
    rw [cost_scale p hps hqi.le]
    exact (inv_mul_cancel₀ hq.ne').le
  have hm := cross_le hp (state_normal hR) hq'
  rw [scale_score (state_normal hR) hc',bits,Real.log_inv,neg_div,sub_neg_eq_add] at hm
  rw [divergence,spectral_reduction (state_normal hR) hp,bits]
  have ht := tangent_log hw.le hq.le (show (0:ℝ) ≤ 1 by norm_num) (fun h => (hq.ne' h).elim)
  have ht' := div_le_div_of_nonneg_right ht hl.le
  change w * _ + (w-q)/log 2 ≤ _
  simp only [add_div,sub_div,mul_one,mul_div_assoc] at ht' ⊢
  linarith only [mul_le_mul_of_nonneg_left hm hw.le,ht']


theorem divergence_average (hp : p ∈ Ioc (1:ℝ) 2) (hK : Complete K) (f : I → J)
    (hcost : ∀ T : Op A B, T.PosSemidef → ∑ j, cost p (output f K T j) ≤ cost p T)
    (hR : State R) {S : J → Op C D} (hS : ∀ j, State (S j))
    {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, output f K R j = w j • S j) :
    ∑ j, w j * divergence p (expect (S j)) ≤ divergence p (expect R) := by
  obtain ⟨s,rfl⟩ := spectrum_exists hR.ps
  have hw1 := output_tr f hK (density s)
  simp only [hr,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,fun j => (hS j).tr,mul_one,
    hR.tr] at hw1
  apply (divergence_glb (state_normal hR) hp).2
  rintro _ ⟨m,hm,hg,rfl⟩
  choose u hu using fun j => spectrum_exists (output_ps f (K := K) hR.ps j)
  choose n hn ht using fun j => sharp_exists (output_ps f (K := K) hg.1.1 j)
  obtain ⟨hc,hd⟩ := data_processing f hK s hR hm hg.2 u n hn hu (fun j => (ht j).symm)
  rw [entropy_formula hR]
  apply le_trans _ hd
  have hb (j) := branch_bound hp (hS j) (hw j) ((hu j).symm.trans (hr j)) (hc j)
  apply le_trans _ (Finset.sum_le_sum (s := Finset.univ) fun j _ => hb j)
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib,hw1]
  simp only [ht]
  exact le_add_of_nonneg_right (div_nonneg
    (sub_nonneg.mpr ((hcost _ hg.1.1).trans hg.1.2)) (Real.log_nonneg (by norm_num)))

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem flag_cost (p : ℝ) (f : I → J) (h : T.PosSemidef) :
    ∑ j, cost p (output f K T j) ≤ ∑ i, cost p (pushOp (K i) T) := by
  simp only [output,Finset.sum_filter]
  exact grouped_outcomes f (fun _ => push_psd _ h) p

theorem divergence_single (hp : p ∈ Ioc (1:ℝ) 2) (hK : Complete K)
    (hcost : ∀ T : Op A B, T.PosSemidef → cost p (∑ i, pushOp (K i) T) ≤ cost p T)
    (hR : State R) :
    divergence p (expect (∑ i, pushOp (K i) R)) ≤ divergence p (expect R) := by
  have hs : State (∑ i, pushOp (K i) R) := by
    refine ⟨posSemidef_sum _ fun _ _ => push_psd _ hR.ps,?_⟩
    rw [trace_sum,push_trace hK,hR.tr]
  have hh := divergence_average hp hK (fun _ => ()) (fun T h => by simpa [output] using hcost T h)
    hR (fun _ => hs) (w := fun _ => 1) (fun _ => zero_le_one) (fun _ => by simp [output])
  simpa using hh

end Mregs
end
end Normalize

section Discard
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
end
end Discard

section Size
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
end
end Size

section Modulus
/-! Direct continuity of the whole increment via a common mixture. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {R T : Op A B} {S : Op C D} {p : ℝ}

def inc (p : ℝ) (R : Op A B) (S : Op C D) :=
  marginal p (expect (grouped R S)) - marginal p (expect S)

def penalty (k t : ℝ) := t * k + ((1+t) * bits (1+t) - t * bits t)

theorem inc_range (hp : p ∈ Ioc (1:ℝ) 2) (h : State R) (hs : State S) :
    0 ≤ inc p R S ∧ inc p R S ≤ bits (Fintype.card (A × B)) :=
  ⟨(entropy_nonneg h).trans (increment_bounds hp h hs).1,
    (increment_bounds hp h hs).2.trans (marginal_bound hp h)⟩

variable {a b t : ℝ}

omit [DecidableEq A] [DecidableEq B] in
theorem state_mix (h : State R) (g : State T) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    State (a • R + b • T) := by
  refine ⟨(h.ps.smul ha).add (g.ps.smul hb),?_⟩
  rw [trace_add,trace_smul,trace_smul,state_trace h,state_trace g,← add_smul,he,one_smul,Complex.one_re]

theorem inc_mix (hp : p ∈ Ioc (1:ℝ) 2) (h : State R) (g : State T) (hs : State S)
    (ha : 0 < a) (hb : 0 < b) (he : a+b=1) :
    a * inc p R S + b * inc p T S ≤ inc p (a • R + b • T) S ∧
    inc p (a • R + b • T) S ≤ a * (inc p R S - bits a) + b * (inc p T S - bits b) := by
  have hh := state_normal (state_product h hs)
  have hg := state_normal (state_product g hs)
  have hm := state_normal (state_product (state_mix h g ha.le hb.le he) hs)
  have hx : expect (grouped (a • R + b • T) S) =
      a • expect (grouped R S) + b • expect (grouped T S) := by
    have hu : grouped (a • R + b • T) S = a • grouped R S + b • grouped T S := by
      ext
      simp only [grouped,of_apply,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
      ring
    rw [hu,← expect_scale,← expect_scale]
    ext X
    simp only [expect,LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,add_mul,trace_add,Complex.add_re]
  unfold inc
  rw [marginal_cross hp hm,marginal_cross hp hh,marginal_cross hp hg,hx]
  have ht := congrArg (fun z => z * marginal p (expect S)) he
  constructor
  · linarith only [ht,cross_concave hp hh hg ha hb]
  · linarith only [ht,cross_mixing hp hh hg ha hb he]

def Split (R T : Op A B) (t : ℝ) : Prop :=
  ∃ P Q : Op A B, State P ∧ State Q ∧ R - T = t • (P - Q)

omit [DecidableEq A] [DecidableEq B] in
theorem split_symm (h : Split R T t) : Split T R t := by
  obtain ⟨P,Q,hp,hq,he⟩ := h
  exact ⟨Q,P,hq,hp,by rw [← neg_sub R,he,← neg_sub P,smul_neg]⟩

theorem inc_side (hp : p ∈ Ioc (1:ℝ) 2) (h : State R) (g : State T) (hs : State S)
    (ht : 0 < t) (he : Split R T t) :
    inc p R S - inc p T S ≤ penalty (bits (Fintype.card (A × B))) t := by
  obtain ⟨P,Q,hu,hv,hx⟩ := he
  have hc : 0 < 1+t := by positivity
  have ha := inv_pos.mpr hc
  have hb := div_pos ht hc
  have h1 : (1+t)⁻¹ + t / (1+t) = 1 := by field_simp
  have hm : (1+t)⁻¹ • R + (t / (1+t)) • Q = (1+t)⁻¹ • T + (t / (1+t)) • P := by
    rw [div_eq_inv_mul,← smul_smul,← smul_smul,← smul_add,← smul_add]
    congr 1
    rw [smul_sub] at hx
    rw [← sub_add_cancel R T,hx]; abel
  have hl := (inc_mix hp h hv hs ha hb h1).1
  have hr := (inc_mix hp g hu hs ha hb h1).2
  rw [hm] at hl
  have hd := mul_le_mul_of_nonneg_left (hl.trans hr) hc.le
  rw [mul_add,mul_inv_cancel_left₀ hc.ne',← mul_assoc,mul_div_cancel₀ _ hc.ne',
    mul_add,mul_inv_cancel_left₀ hc.ne',← mul_assoc,mul_div_cancel₀ _ hc.ne'] at hd
  unfold penalty
  have hi : bits (1+t)⁻¹ = -bits (1+t) := by rw [bits,bits,Real.log_inv,neg_div]
  have hj : bits (t/(1+t)) = bits t - bits (1+t) := by rw [bits,bits,bits,Real.log_div ht.ne' hc.ne',sub_div]
  rw [hi,hj] at hd
  linarith only [hd,mul_le_mul_of_nonneg_left (inc_range hp hu hs).2 ht.le,
    mul_nonneg ht.le (inc_range hp hv hs).1]

theorem inc_modulus (hp : p ∈ Ioc (1:ℝ) 2) (h : State R) (g : State T) (hs : State S)
    (ht : 0 ≤ t) (he : Split R T t) :
    |inc p R S - inc p T S| ≤ penalty (bits (Fintype.card (A × B))) t := by
  rcases ht.eq_or_lt with rfl|ht
  · obtain ⟨_,_,_,_,hh⟩ := he
    rw [zero_smul,sub_eq_zero] at hh
    simp [hh,penalty,bits]
  exact abs_sub_le_iff.mpr ⟨inc_side hp h g hs ht he,inc_side hp g h hs ht (split_symm he)⟩


theorem penalty_continuous (k : ℝ) : Continuous (penalty k) := by
  have he : penalty k = fun t => t*k + ((1+t)*log (1+t) - t*log t) / log 2 := by
    funext t
    simp only [penalty,bits,sub_div,mul_div_assoc]
  rw [he]
  exact (continuous_id.mul continuous_const).add
    (((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).sub
      Real.continuous_mul_log).div_const _)

theorem penalty_uniform {ε : ℝ} (he : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (k t : ℝ), 0 ≤ k → 0 ≤ t → t^2 < δ → penalty k t ≤ ε * (1+k) := by
  obtain ⟨d,hd,hh⟩ := Metric.continuousAt_iff.mp ((penalty_continuous 0).continuousAt (x := 0)) ε he
  refine ⟨(min d ε)^2,by have := lt_min hd he; positivity,?_⟩
  intro k t hk ht hδ
  have hb : t < min d ε := by nlinarith [lt_min hd he]
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hb
  have h0 : penalty 0 0 = 0 := by simp [penalty,bits]
  have hz := hh (x := t) (by simpa [Real.dist_eq,abs_of_nonneg ht] using h1)
  rw [Real.dist_eq,h0,sub_zero] at hz
  have ha := (le_abs_self _).trans hz.le
  unfold penalty at *
  linarith only [ha,mul_le_mul_of_nonneg_right h2.le hk]

theorem size_nonneg (h : State R) : 0 ≤ bits (Fintype.card (A × B)) := by
  have hi := size_pos h
  have h1 : 1 ≤ (Fintype.card (A × B) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (A × B) by exact_mod_cast hi)
  exact div_nonneg (Real.log_nonneg h1) (Real.log_nonneg (by norm_num))

end Mregs
end
end Modulus

section Distance
/-! Exact signed decomposition at pure-state trace distance. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {R T : Op A B} {S : Op C D} {p : ℝ}

variable {X Y : Op A B} {t : ℝ}

omit [DecidableEq A] [DecidableEq B] in
theorem signed_positive (hX : X.IsHermitian) (ht : 0 < t)
    (h3 : X * X * X = t^2 • X) : (X * X + t • X).PosSemidef := by
  have hp := posSemidef_conjTranspose_mul_self (X * X + t • X)
  rw [conjTranspose_add,conjTranspose_smul,star_trivial,conjTranspose_mul,hX.eq] at hp
  have he : (X * X + t • X) * (X * X + t • X) = (t^2+t^2) • (X * X + t • X) := by
    rw [add_mul,mul_add,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
      ← mul_assoc,← mul_assoc,h3,smul_mul_assoc]
    rw [add_smul (t^2) (t^2)]
    simp only [smul_add,smul_smul,← sq,mul_comm t (t^2)]
    abel
  rw [he] at hp
  have ht' : 0 < t^2 + t^2 := by positivity
  have hh := hp.smul (inv_pos.mpr ht').le
  rwa [inv_smul_smul₀ ht'.ne'] at hh

omit [DecidableEq A] [DecidableEq B] in
theorem signed_part (hX : X.IsHermitian) (ht : 0 < t) (hx : X.trace.re = 0)
    (h2 : (X * X).trace.re = t^2+t^2) (h3 : X * X * X = t^2 • X) :
    State ((t^2+t^2)⁻¹ • (X * X + t • X)) := by
  refine ⟨(signed_positive hX ht h3).smul (by positivity),?_⟩
  rw [trace_smul,trace_add,trace_smul,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.add_re,Complex.re_ofReal_mul,hx,h2,mul_zero,add_zero,inv_mul_cancel₀ (by positivity)]

omit [DecidableEq A] [DecidableEq B] in
theorem cubic_split (h : State X) (g : State Y) (ht : 0 ≤ t)
    (h2 : ((X-Y)*(X-Y)).trace.re = t^2+t^2)
    (h3 : (X-Y)*(X-Y)*(X-Y) = t^2 • (X-Y)) : Split X Y t := by
  have hd := h.ps.isHermitian.sub g.ps.isHermitian
  have hx : (X-Y).trace.re = 0 := by rw [trace_sub,Complex.sub_re,h.tr,g.tr,sub_self]
  rcases ht.eq_or_lt with rfl|ht
  · have hh := posSemidef_conjTranspose_mul_self (X-Y)
    rw [hd.eq] at hh
    have he := hh.trace_eq_zero_iff.mp (by rw [trace_real hh,h2]; simp)
    have hz : (X-Y)ᴴ * (X-Y) = 0 := by rw [hd.eq,he]
    exact ⟨X,X,h,h,by rw [zero_smul]; exact conjTranspose_mul_self_eq_zero.mp hz⟩
  refine ⟨_,_,signed_part hd ht hx h2 h3,signed_part hd.neg ht ?_ ?_ ?_,?_⟩
  · rw [trace_neg,Complex.neg_re,hx,neg_zero]
  · simpa only [neg_mul,mul_neg,neg_neg] using h2
  · simpa only [neg_mul,mul_neg,neg_neg,smul_neg] using congrArg Neg.neg h3
  · simp only [neg_mul,mul_neg,neg_neg,smul_neg,← smul_sub,add_sub_add_left_eq_sub,
      sub_neg_eq_add,← add_smul,smul_smul]
    have he : t * ((t ^ 2 + t ^ 2)⁻¹ * (t+t)) = 1 := by field_simp
    rw [he,one_smul]

omit [DecidableEq A] [DecidableEq B] in
theorem ket_trace (M : Matrix A B ℂ) : (ket M).trace = corr (vec M) (vec M) := by
  rw [ket,trace_vecMulVec,dotProduct_comm,corr]

omit [DecidableEq A] [DecidableEq B] in
theorem ket_idem {M : Matrix A B ℂ} (h : State (ket M)) : ket M * ket M = ket M := by
  have hh := state_trace h
  rw [ket_trace] at hh
  rw [ket,vecMulVec_mul_vecMulVec,← corr,hh,one_smul]

omit [DecidableEq A] [DecidableEq B] in
theorem ket_overlap (M N : Matrix A B ℂ) :
    (ket M * ket N).trace.re = ‖corr (vec M) (vec N)‖^2 ∧
    ket M * ket N * ket M = (‖corr (vec M) (vec N)‖^2 : ℝ) • ket M := by
  let a := corr (vec M) (vec N)
  have he : corr (vec N) (vec M) = star a := (corr_flip _ _).symm
  have ha : a * star a = (‖a‖^2 : ℝ) := by rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  constructor
  · rw [ket,ket,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_comm,smul_dotProduct,
      ← corr,← corr,he,smul_eq_mul,show corr (vec M) (vec N) = a from rfl,ha,Complex.ofReal_re]
  · rw [ket,ket,vecMulVec_mul_vecMulVec,vecMulVec_mul_vecMulVec,smul_dotProduct,← corr,← corr,he,
      smul_eq_mul,show corr (vec M) (vec N) = a from rfl,ha]
    ext
    simp only [vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply,Complex.real_smul]
    ring


def pureDist (M N : Matrix A B ℂ) := √(1-‖corr (vec M) (vec N)‖^2)

omit [DecidableEq A] [DecidableEq B] in
theorem pure_moments {M N : Matrix A B ℂ} (hM : State (ket M)) (hN : State (ket N)) :
    (pureDist M N)^2 = 1-‖corr (vec M) (vec N)‖^2 ∧
    ((ket M-ket N)*(ket M-ket N)).trace.re = (pureDist M N)^2 + (pureDist M N)^2 ∧
    (ket M-ket N)*(ket M-ket N)*(ket M-ket N) = (pureDist M N)^2 • (ket M-ket N) := by
  let X := ket M
  let Y := ket N
  let f := ‖corr (vec M) (vec N)‖^2
  have hx : X*X = X := ket_idem hM
  have hy : Y*Y = Y := ket_idem hN
  have hxy : X*Y*X = f • X := (ket_overlap M N).2
  have hf : ‖corr (vec N) (vec M)‖^2 = f := by rw [← corr_flip,norm_star]
  have hyx : Y*X*Y = f • Y := by rw [← hf]; exact (ket_overlap N M).2
  have ht : (X*Y).trace.re = f := (ket_overlap M N).1
  have h2 : ((X-Y)*(X-Y)).trace.re = (1-f)+(1-f) := by
    rw [sub_mul,mul_sub,mul_sub,hx,hy,trace_sub,trace_sub,trace_sub,trace_mul_comm Y,
      Complex.sub_re,Complex.sub_re,Complex.sub_re,ht,show X.trace.re=1 from hM.tr,
      show Y.trace.re=1 from hN.tr]
    ring
  have hd := hM.ps.isHermitian.sub hN.ps.isHermitian
  have hp := posSemidef_conjTranspose_mul_self (X-Y)
  rw [show (X-Y)ᴴ = X-Y from hd.eq] at hp
  have h0 : 0 ≤ 1-f := by linarith only [h2,(Complex.nonneg_iff.mp hp.trace_nonneg).1]
  have he : (pureDist M N)^2 = 1-f := Real.sq_sqrt h0
  refine ⟨he,by rw [he]; exact h2,?_⟩
  rw [he]
  change (X-Y)*(X-Y)*(X-Y) = (1-f) • (X-Y)
  rw [show (X-Y)*(X-Y)=X-X*Y-(Y*X-Y) by rw [sub_mul,mul_sub,mul_sub,hx,hy],
    sub_mul,sub_mul,sub_mul,mul_sub,mul_sub,mul_sub,mul_sub,
    hx,hy,hxy,hyx,mul_assoc X Y Y,hy,mul_assoc Y X X,hx,sub_smul,one_smul,smul_sub]
  abel

omit [DecidableEq A] [DecidableEq B] in
theorem pure_distance_split {M N : Matrix A B ℂ} (hM : State (ket M)) (hN : State (ket N)) :
    (pureDist M N)^2 = 1-‖corr (vec M) (vec N)‖^2 ∧ Split (ket M) (ket N) (pureDist M N) := by
  obtain ⟨he,h2,h3⟩ := pure_moments hM hN
  exact ⟨he,cubic_split hM hN (Real.sqrt_nonneg _) h2 h3⟩

def lastK (A : Type) [DecidableEq A] (i : B) : Matrix A (A × B) ℂ :=
  .of fun a j => if (a,i) = j then 1 else 0

theorem last_complete : Complete (lastK (B := B) A) := by
  unfold Complete
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [Matrix.sum_apply,mul_apply,conjTranspose_apply,lastK,Matrix.one_apply,ite_and]
  split_ifs <;> simp_all

def reduceLast (T : Op (A × B) C) := ∑ i : C, pushOp (lastK (A × B) i) T

theorem reduce_pure (ψ : Triple A B C) : reduceLast (ket ψ) = reduced ψ := by
  ext
  simp [reduceLast,push_apply,mul_apply,lastK,ket,vec,vecMulVec_apply,Matrix.sum_apply,
    conjTranspose_apply,apply_ite (starRingEnd ℂ),reduced]

theorem whole_state {ψ : Triple A B C} (h : unitVec ψ) : State (ket ψ) := by
  refine ⟨ket_ps _,?_⟩
  have ht := push_trace (last_complete (A := A × B) (B := C)) (ket ψ)
  rw [← trace_sum,← reduceLast,reduce_pure] at ht
  rw [← ht]
  exact h

theorem split_last {M N : Op (A × B) C} (h : Split M N t) :
    Split (reduceLast M) (reduceLast N) t := by
  obtain ⟨P,Q,hp,hq,he⟩ := h
  refine ⟨_,_,sum_state last_complete hp,sum_state last_complete hq,?_⟩
  simp only [reduceLast,← Finset.sum_sub_distrib,← map_sub,he,Finset.smul_sum,push_scale]

theorem marginal_split {ψ φ : Triple A B C} (h : unitVec ψ) (g : unitVec φ) :
    Split (reduced ψ) (reduced φ) (pureDist ψ φ) := by
  rw [← reduce_pure,← reduce_pure]
  exact split_last (pure_distance_split (whole_state h) (whole_state g)).2


variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E]

omit [DecidableEq C] [DecidableEq A] [DecidableEq B] in
theorem pure_state {ψ : Triple A B C} (hψ : unitVec ψ) : State (reduced ψ) := ⟨reduced_psd _,hψ⟩

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] in
theorem unit_product {ψ : Triple A B C} {Y : Triple D E F} (hψ : unitVec ψ) (hY : unitVec Y) :
    unitVec (productVec ψ Y) := by
  rw [unitVec,reduced_product]
  exact (state_product (pure_state hψ) (pure_state hY)).tr

/-- Lemma 3.2 with the single mixing penalty and dimension of AB. -/
theorem pure_modulus (hp : p ∈ Ioc (1:ℝ) 2) {ψ φ : Triple A B C} {Y : Triple D E F}
    (h : unitVec ψ) (g : unitVec φ) (hY : unitVec Y) :
    |(pureCost p (productVec ψ Y) - pureCost p Y) -
      (pureCost p (productVec φ Y) - pureCost p Y)| ≤
      penalty (bits (Fintype.card (A × B))) (pureDist ψ φ) := by
  unfold pureCost
  rw [reduced_product,reduced_product]
  exact inc_modulus hp (pure_state h) (pure_state g) (pure_state hY) (Real.sqrt_nonneg _)
    (marginal_split h g)

end Mregs
end
end Distance

section Cut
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
end
end Cut

section Local
/-! Pure branches of local instruments. For the third party V is the
complex conjugate of the physical Kraus matrix, so the action is ψ V†. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {R T : Op A B} {S : Op C D} {p : ℝ}

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  {w : I → ℝ} {ψ : Triple A B C}

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem reduce_scale {w : ℝ} (hw : 0 ≤ w) (φ : Triple A B C) :
    reduced (√w • φ) = w • reduced φ := by
  rw [reduced,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← sq,Real.sq_sqrt hw]
  rfl

omit [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem other_scale {w : ℝ} (hw : 0 ≤ w) (φ : Triple A B C) :
    other (√w • φ) = w • other φ := by
  have he : wide (√w • φ) = √w • wide φ := rfl
  rw [other,he,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,
    Real.sq_sqrt hw]
  rfl

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
  [Fintype D] [Fintype E] [Fintype C] in
theorem wide_mul (M : Matrix (D × E) (A × B) ℂ) (ψ : Triple A B C) :
    wide (M * ψ) = M * wide ψ := rfl

omit [Fintype C] [DecidableEq I] [DecidableEq C] [DecidableEq D] [DecidableEq E] in
theorem other_average {K : I → Matrix (D × E) (A × B) ℂ} (hK : Complete K)
    {φ : I → Triple D E C} (hw : ∀ i, 0 ≤ w i) (he : ∀ i, K i * ψ = √(w i) • φ i) :
    ∑ i, w i • other (φ i) = other ψ := by
  have hh (i) : w i • other (φ i) = (wide ψ)ᴴ * ((K i)ᴴ * K i) * wide ψ := by
    rw [← other_scale (hw i),← he,other,wide_mul,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [hh,← Matrix.sum_mul,← Matrix.mul_sum,show ∑ i, (K i)ᴴ * K i = 1 from hK,
    Matrix.mul_one]
  rfl

theorem moveAB (hp : p ∈ Ioc (1:ℝ) 2) {K : I → Matrix (D × E) (A × B) ℂ} (hK : Complete K)
    (hk : ∀ T : Op A B, T.PosSemidef → ∑ i, cost p (pushOp (K i) T) ≤ cost p T)
    (h : unitVec ψ) {φ : I → Triple D E C} (g : ∀ i, unitVec (φ i))
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, K i * ψ = √(w i) • φ i) :
    ∑ i, w i * pureCost p (φ i) ≤ pureCost p ψ := by
  have hh (i) : output id K (reduced ψ) i = w i • reduced (φ i) := by
    rw [← reduce_scale (hw i),← he,output,Finset.sum_filter]
    simp [push_apply,reduced,conjTranspose_mul,Matrix.mul_assoc]
  have hW := divergence_average hp hK id
    (fun T hT => (flag_cost p id hT).trans (hk T hT)) (pure_state h) (fun i => pure_state (g i)) hw hh
  have hZ := entropy_concave (fun i => other_state (g i)) hw (other_state h) (other_average hK hw he)
  simp only [pureCost,marginal,← other_entropy h,← other_entropy (g _),mul_add,
    Finset.sum_add_distrib] at hZ ⊢
  exact add_le_add hZ hW

theorem moveA (hp : p ∈ Ioc (1:ℝ) 2) {V : I → Matrix D A ℂ} (hV : Complete V)
    (h : unitVec ψ) {φ : I → Triple D B C} (g : ∀ i, unitVec (φ i))
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, leftAct (V i) * ψ = √(w i) • φ i) :
    ∑ i, w i * pureCost p (φ i) ≤ pureCost p ψ :=
  moveAB hp (left_complete B hV) (fun _ hT => cost_left hp hV hT) h g hw he

theorem moveB (hp : p ∈ Ioc (1:ℝ) 2) {V : I → Matrix D B ℂ} (hV : Complete V)
    (h : unitVec ψ) {φ : I → Triple A D C} (g : ∀ i, unitVec (φ i))
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, rightAct (V i) * ψ = √(w i) • φ i) :
    ∑ i, w i * pureCost p (φ i) ≤ pureCost p ψ :=
  moveAB hp (right_complete A hV) (fun _ hT => cost_right hp hV hT) h g hw he

omit [DecidableEq I] [DecidableEq D] in
theorem moveC (hp : p ∈ Ioc (1:ℝ) 2) {V : I → Matrix D C ℂ} (hV : Complete V)
    (h : unitVec ψ) {φ : I → Triple A B D} (g : ∀ i, unitVec (φ i))
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, ψ * (V i)ᴴ = √(w i) • φ i) :
    ∑ i, w i * pureCost p (φ i) ≤ pureCost p ψ := by
  apply marginal_concave hp (fun i => pure_state (g i)) hw (pure_state h)
  have hh (i) : w i • reduced (φ i) = ψ * ((V i)ᴴ * V i) * ψᴴ := by
    rw [← reduce_scale (hw i),← he,reduced,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  simp only [hh,← Matrix.sum_mul,← Matrix.mul_sum,show ∑ i, (V i)ᴴ * V i = 1 from hV,
    Matrix.mul_one]
  rfl


variable {F G H : Type} [Fintype F] [Fintype G] [Fintype H]
  [DecidableEq F] [DecidableEq G] [DecidableEq H]

omit [Fintype A] [Fintype B] [Fintype C] [Fintype F] [Fintype G] [Fintype H]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq F] [DecidableEq G] [DecidableEq H] in
theorem prod_scale (r : ℝ) (ψ : Triple A B C) (Y : Triple F G H) :
    productVec (r • ψ) Y = r • productVec ψ Y := by
  ext; simp [productVec,Complex.real_smul,mul_assoc]

omit [Fintype C] [Fintype D] [Fintype H] [DecidableEq A] [DecidableEq C] [DecidableEq D]
  [DecidableEq H] in
theorem prod_left (V : Matrix D A ℂ) (ψ : Triple A B C) (Y : Triple F G H) :
    leftAct (leftAct V) * productVec ψ Y = productVec (leftAct V * ψ) Y := by
  ext
  simp [leftAct,tens,productVec,mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    Finset.sum_mul,mul_assoc]

omit [Fintype C] [Fintype D] [Fintype H] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq H] in
theorem prod_right (V : Matrix D B ℂ) (ψ : Triple A B C) (Y : Triple F G H) :
    rightAct (leftAct V) * productVec ψ Y = productVec (rightAct V * ψ) Y := by
  ext
  simp [rightAct,leftAct,tens,productVec,mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    Finset.sum_mul,mul_assoc]

omit [Fintype A] [Fintype B] [Fintype D] [Fintype F] [Fintype G] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] [DecidableEq F] [DecidableEq G] in
theorem prod_last (V : Matrix D C ℂ) (ψ : Triple A B C) (Y : Triple F G H) :
    productVec ψ Y * (leftAct V)ᴴ = productVec (ψ * Vᴴ) Y := by
  ext
  simp [leftAct,tens,productVec,mul_apply,Fintype.sum_prod_type,Matrix.one_apply,conjTranspose_apply,
    Finset.mul_sum,apply_ite (starRingEnd ℂ),mul_assoc,mul_comm,mul_left_comm]

end Mregs
end
end Local

section Boxes
/-! The finite-box argument and a simultaneous limit over finite sets of
directions. An ultrafilter replaces the diagonal subsequence in (21). -/
noncomputable section
open Filter Topology Set
namespace Mregs

variable {S : Type*} [AddCommMonoid S] {n : ℕ} {c : ℝ}

def translateBy (z : S) (f : S → ℝ) := fun y => f (z + y)

structure Average (S : Type*) where
  L : (S → ℝ) →ₗ[ℝ] ℝ
  constant : ∀ a, L (fun _ => a) = a
  mono : ∀ {f g}, (∀ y, f y ≤ g y) → L f ≤ L g

def startAvg (S : Type*) [AddCommMonoid S] : Average S where
  L := LinearMap.proj 0
  constant _ := rfl
  mono h := h 0

def sweep (n : ℕ) (z : S) (M : Average S) : Average S where
  L := {
    toFun f := (∑ i ∈ Finset.range (n+1), M.L (translateBy (i • z) f)) / (n+1 : ℝ)
    map_add' f g := by
      have h (a : S) : translateBy a (f+g) = translateBy a f + translateBy a g := rfl
      simp only [h,map_add,Finset.sum_add_distrib,add_div]
    map_smul' r f := by
      have h (a : S) : translateBy a (r • f) = r • translateBy a f := rfl
      simp only [h,map_smul,smul_eq_mul,← Finset.mul_sum,mul_div_assoc,RingHom.id_apply] }
  constant a := by
    change (∑ _i ∈ Finset.range (n+1), M.L (fun _ => a)) / (n+1 : ℝ) = a
    rw [M.constant,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  mono h := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => M.mono (fun y => h _))
    (by positivity)

omit [AddCommMonoid S] in
theorem avg_range (M : Average S) {f : S → ℝ} (hf : ∀ x, f x ∈ Icc 0 c) :
    M.L f ∈ Icc 0 c :=
  ⟨(M.constant 0).symm.le.trans (M.mono (fun x => (hf x).1)),
    (M.mono (g := fun _ => c) (fun x => (hf x).2)).trans (M.constant c).le⟩

def Controls (n : ℕ) (M : Average S) (x : S) :=
  ∀ (f : S → ℝ) (c : ℝ), (∀ y, f y ∈ Icc 0 c) →
    |M.L (translateBy x f) - M.L f| ≤ c / (n+1 : ℝ)

theorem sweep_controls (M : Average S) (n : ℕ) (z : S) : Controls n (sweep n z M) z := by
  intro f c hf
  let g (i : ℕ) := M.L (translateBy (i • z) f)
  have he (i : ℕ) : M.L (translateBy (i • z) (translateBy z f)) = g (i+1) := by
    unfold g
    congr 1
    funext y
    simp only [translateBy,add_smul,one_smul,add_left_comm,add_comm]
  have hg (i : ℕ) : g i ∈ Icc 0 c := avg_range M (fun y => hf _)
  change |(∑ i ∈ Finset.range (n+1), M.L (translateBy (i • z) (translateBy z f))) / (n+1 : ℝ) -
    (∑ i ∈ Finset.range (n+1), g i) / (n+1 : ℝ)| ≤ _
  simp only [he,← sub_div,← Finset.sum_sub_distrib,Finset.sum_range_sub,abs_div,
    abs_of_pos (show 0 < (n+1 : ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hg 0).1).trans (hg _).2,
    (sub_le_self _ (hg _).1).trans (hg 0).2⟩

theorem sweep_preserves {M : Average S} {x : S} (h : Controls n M x) (z : S) :
    Controls n (sweep n z M) x := by
  intro f c hf
  have he (i : ℕ) : translateBy (i • z) (translateBy x f) = translateBy x (translateBy (i • z) f) := by
    funext y; simp only [translateBy,add_left_comm]
  have hh (i : ℕ) : |M.L (translateBy (i • z) (translateBy x f)) - M.L (translateBy (i • z) f)| ≤
      c / (n+1 : ℝ) := by
    rw [he]
    exact h _ c (fun _ => hf _)
  change |(∑ i ∈ Finset.range (n+1), M.L (translateBy (i • z) (translateBy x f))) / (n+1 : ℝ) -
    (∑ i ∈ Finset.range (n+1), M.L (translateBy (i • z) f)) / (n+1 : ℝ)| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (show 0 < (n+1 : ℝ) by positivity),← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun i _ => hh i).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    mul_div_cancel₀ _ (by positivity : (n+1 : ℝ) ≠ 0)]

theorem finite_box (s : Finset S) (n : ℕ) : ∃ M : Average S, ∀ x ∈ s, Controls n M x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨startAvg S,by simp⟩
  | @insert z s _ ih =>
    obtain ⟨M,hM⟩ := ih
    refine ⟨sweep n z M,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact sweep_controls _ _ _
    · exact sweep_preserves (hM x h) _

open scoped Classical

def boxes (b : Finset S × ℕ) : Average S := (finite_box b.1 b.2).choose

def boxFilter (S : Type*) : Filter (Finset S × ℕ) := ↑(Ultrafilter.of (atTop : Filter (Finset S × ℕ)))

instance box_nonempty (S : Type*) : (boxFilter S).NeBot := by
  unfold boxFilter
  infer_instance

def sampled (f : S → ℝ) (b : Finset S × ℕ) : ℝ := (boxes b).L f
def mean (f : S → ℝ) := limUnder (boxFilter S) (sampled f)

theorem mean_limit {f : S → ℝ} (hf : ∀ y, f y ∈ Icc 0 c) :
    Tendsto (sampled f) (boxFilter S) (𝓝 (mean f)) := by
  let u : Ultrafilter (Finset S × ℕ) := Ultrafilter.of atTop
  have hu : Icc 0 c ∈ u.map (sampled f) :=
    Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall fun b => avg_range (boxes b) hf)
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hu
  apply tendsto_nhds_limUnder
  exact ⟨x,hx⟩

theorem mean_constant (S : Type*) [AddCommMonoid S] {f : S → ℝ} {a : ℝ} (h : ∀ y, f y = a) :
    mean f = a := by
  have he : sampled f = fun _ => a := by
    funext b
    rw [sampled,funext h,(boxes b).constant]
  rw [mean,he]
  exact tendsto_const_nhds.limUnder_eq

theorem mean_range {f : S → ℝ} (hf : ∀ y, f y ∈ Icc 0 c) : mean f ∈ Icc 0 c := by
  apply isClosed_Icc.mem_of_tendsto (mean_limit hf)
  exact Eventually.of_forall fun b => avg_range (boxes b) hf

theorem shift_limit (z : S) {f : S → ℝ} (hf : ∀ y, f y ∈ Icc 0 c) :
    mean (translateBy z f) = mean f := by
  have hu : boxFilter S ≤ atTop := Ultrafilter.of_le _
  have hz : Tendsto (fun b : Finset S × ℕ => b.2) (boxFilter S) atTop := by
    apply Tendsto.mono_left _ hu
    exact tendsto_atTop.mpr fun n => (eventually_ge_atTop (∅,n)).mono fun _ h => h.2
  have hc : Tendsto (fun b : Finset S × ℕ => c / (b.2 + 1 : ℝ)) (boxFilter S) (𝓝 0) := by
    simpa only [Function.comp_def,mul_one_div,mul_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hz).const_mul c
  have hl := ((mean_limit (f := translateBy z f) (c := c) (fun y => hf _)).sub (mean_limit hf)).abs
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto hl hc
  have hev := (eventually_ge_atTop (({z},0) : Finset S × ℕ)).filter_mono hu
  filter_upwards [hev] with b h
  have hz' : z ∈ b.1 := h.1 (Finset.mem_singleton_self z)
  exact (finite_box b.1 b.2).choose_spec z hz' f c hf

/-- The formula adds the first argument to a spectator. -/
def difference (F : S → ℝ) (x y : S) := F (x+y) - F y

structure BoundedGains (F k : S → ℝ) : Prop where
  bounded : ∀ x y, difference F x y ∈ Icc 0 (k x)

variable {F k : S → ℝ}

def additiveMean (h : BoundedGains F k) : S →+ ℝ where
  toFun x := mean (difference F x)
  map_zero' := mean_constant S (fun y => by simp [difference])
  map_add' x y := by
    have he : difference F (x+y) = translateBy y (difference F x) + difference F y := by
      funext u
      simp only [difference,translateBy,Pi.add_apply,add_assoc]; ring
    have hh := (mean_limit (f := translateBy y (difference F x)) (c := k x) (fun u => h.bounded x _)).add
      (mean_limit (h.bounded y))
    rw [shift_limit y (h.bounded x)] at hh
    apply tendsto_nhds_unique (mean_limit (h.bounded (x+y)))
    apply hh.congr
    intro b
    simp only [sampled,he,map_add]

theorem mean_average (h : BoundedGains F k) {I : Type} [Fintype I] (x : S) (w : I → ℝ) (u : I → S)
    (ha : ∀ y, ∑ i, w i * difference F (u i) y ≤ difference F x y) :
    ∑ i, w i * additiveMean h (u i) ≤ additiveMean h x := by
  have ht := tendsto_finsetSum Finset.univ
    (fun i _ => (mean_limit (h.bounded (u i))).const_mul (w i))
  apply le_of_tendsto_of_tendsto ht (mean_limit (h.bounded x))
  apply Eventually.of_forall
  intro b
  have hh := (boxes b).mono (f := ∑ i, w i • difference F (u i)) (g := difference F x)
    (fun y => by simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using ha y)
  simpa only [sampled,map_sum,map_smul,smul_eq_mul] using hh

theorem mean_close (h : BoundedGains F k) {x y : S} {r : ℝ}
    (hc : ∀ u, |difference F x u - difference F y u| ≤ r) :
    |additiveMean h x - additiveMean h y| ≤ r := by
  apply le_of_tendsto ((mean_limit (h.bounded x)).sub (mean_limit (h.bounded y))).abs
  apply Eventually.of_forall
  intro b
  have side (f g : S → ℝ) (hfg : ∀ u, f u - g u ≤ r) : sampled f b - sampled g b ≤ r := by
    rw [sampled,sampled,← map_sub]
    exact ((boxes b).mono (g := fun _ => r) hfg).trans ((boxes b).constant r).le
  exact abs_sub_le_iff.mpr ⟨side _ _ (fun u => (abs_sub_le_iff.mp (hc u)).1),
    side _ _ (fun u => (abs_sub_le_iff.mp (hc u)).2)⟩

end Mregs
end
end Boxes

section Systems
/-! Arbitrary finite pure triples modulo permutations of local coordinates.
This small equivalence relation suffices to make regrouped products into a
commutative monoid. Unitary invariance will follow from instruments. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

structure Input where
  A : Type
  B : Type
  C : Type
  [fa : Fintype A]
  [fb : Fintype B]
  [fc : Fintype C]
  [da : DecidableEq A]
  [db : DecidableEq B]
  [dc : DecidableEq C]
  ψ : Triple A B C
  unit : unitVec ψ

attribute [instance] Input.fa Input.fb Input.fc Input.da Input.db Input.dc

variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
  [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq E] [DecidableEq F]

def pack (ψ : Triple A B C) (h : unitVec ψ) : Input := ⟨A,B,C,ψ,h⟩

def rename (x y : Input) := ∃ (f : x.A ≃ y.A) (g : x.B ≃ y.B) (h : x.C ≃ y.C),
  ∀ a b c, x.ψ (a,b) c = y.ψ (f a,g b) (h c)

theorem rename_refl (x : Input) : rename x x :=
  ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,fun _ _ _ => rfl⟩

theorem rename_symm {x y : Input} (h : rename x y) : rename y x := by
  obtain ⟨e,f,g,h⟩ := h
  refine ⟨e.symm,f.symm,g.symm,fun a b c => ?_⟩
  rw [h,e.apply_symm_apply,f.apply_symm_apply,g.apply_symm_apply]

theorem rename_trans {x y z : Input} (h : rename x y) (g : rename y z) : rename x z := by
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨d,e,f,g⟩ := g
  exact ⟨a.trans d,b.trans e,c.trans f,fun i j k => (h i j k).trans (g _ _ _)⟩

def formats : Setoid Input := ⟨rename,rename_refl,rename_symm,rename_trans⟩
def Register := Quotient formats
def reg (x : Input) : Register := Quotient.mk formats x
def productInput (x y : Input) := pack (productVec x.ψ y.ψ) (unit_product x.unit y.unit)

theorem rename_product {x y u v : Input} (h : rename x u) (g : rename y v) :
    rename (productInput x y) (productInput u v) := by
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨d,e,f,g⟩ := g
  refine ⟨a.prodCongr d,b.prodCongr e,c.prodCongr f,?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ ⟨r,s⟩
  exact congrArg₂ (· * ·) (h i k r) (g j l s)

def emptyInput : Input := pack (A := Unit) (B := Unit) (C := Unit) (.of fun _ _ => 1)
  (by simp [unitVec,reduced,trace,diag_apply,mul_apply])

instance regAdd : Add Register :=
  ⟨Quotient.lift₂ (fun x y => reg (productInput x y))
    (fun _ _ _ _ h g => Quotient.sound (rename_product h g))⟩

instance regZero : Zero Register := ⟨reg emptyInput⟩

theorem reg_add (x y : Input) : reg x + reg y = reg (productInput x y) := rfl

theorem reg_sound {x y : Input} (h : rename x y) : reg x = reg y := Quotient.sound h

theorem reg_zero_add (x : Register) : 0 + x = x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    apply reg_sound (x := productInput emptyInput x)
    refine ⟨Equiv.punitProd _,Equiv.punitProd _,Equiv.punitProd _,fun i j k => ?_⟩
    exact one_mul _

theorem reg_comm (x y : Register) : x+y = y+x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      apply reg_sound (x := productInput x y) (y := productInput y x)
      exact ⟨Equiv.prodComm _ _,Equiv.prodComm _ _,Equiv.prodComm _ _,fun _ _ _ => mul_comm _ _⟩

theorem reg_assoc (x y z : Register) : (x+y)+z = x+(y+z) := by
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      induction z using Quotient.inductionOn with
      | _ z =>
        apply reg_sound (x := productInput (productInput x y) z) (y := productInput x (productInput y z))
        exact ⟨Equiv.prodAssoc _ _ _,Equiv.prodAssoc _ _ _,Equiv.prodAssoc _ _ _,
          fun _ _ _ => mul_assoc _ _ _⟩

instance regMonoid : AddCommMonoid Register where
  add_assoc := reg_assoc
  zero_add := reg_zero_add
  add_zero x := (reg_comm x 0).trans (reg_zero_add x)
  add_comm := reg_comm
  nsmul := nsmulRec

def logSize (x : Input) := bits (Fintype.card (x.A × x.B))
def width : Register →+ ℝ where
  toFun := Quotient.lift logSize (by
    intro x y h
    obtain ⟨a,b,c,_⟩ := h
    unfold logSize
    rw [Fintype.card_congr (a.prodCongr b)])
  map_zero' := by
    change bits (Fintype.card (Unit × Unit)) = 0
    simp [bits]
  map_add' x y := by
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        change bits (Fintype.card ((x.A × y.A) × (x.B × y.B))) = logSize x + logSize y
        rw [Fintype.card_congr (Equiv.prodProdProdComm _ _ _ _),Fintype.card_prod,Nat.cast_mul,
          logSize,logSize,bits,bits,bits,Real.log_mul (size_pos (pure_state x.unit)).ne'
            (size_pos (pure_state y.unit)).ne',add_div]

theorem width_nonneg (x : Register) : 0 ≤ width x := by
  induction x using Quotient.inductionOn with
  | _ x => exact size_nonneg (pure_state x.unit)

end Mregs
end
end Systems

section Reindex
/-! Coordinate changes are deterministic local instruments. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
  [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq E] [DecidableEq F] {p : ℝ}

def perm (e : A ≃ B) : Matrix A B ℂ := .of fun i j => if e i = j then 1 else 0

omit [DecidableEq A] in
theorem perm_complete (e : A ≃ B) : Complete (fun _ : Unit => perm e) := by
  unfold Complete
  rw [Fintype.sum_unique]
  ext i j
  rw [mul_apply,← e.symm.sum_comp]
  simp [perm,conjTranspose_apply,one_apply,apply_ite (starRingEnd ℂ)]
  simp only [eq_comm (a := j) (b := i)]

omit [DecidableEq C] [DecidableEq D] [DecidableEq E] in
theorem unit_after {K : Matrix (D × E) (A × B) ℂ}
    (h : Complete (fun _ : Unit => K)) {ψ : Triple A B C} (hψ : unitVec ψ) : unitVec (K*ψ) := by
  have ht := push_trace h (reduced ψ)
  rw [Fintype.sum_unique] at ht
  have he : reduced (K * ψ) = pushOp K (reduced ψ) := by
    simp [reduced,conjTranspose_mul,push_apply,Matrix.mul_assoc]
  rw [unitVec,he,ht]; exact hψ

omit [DecidableEq C] in
theorem permutation_le (hp : p ∈ Ioc (1:ℝ) 2) {ψ : Triple A B C} {φ : Triple D E F}
    (h : unitVec ψ) (g : unitVec φ) (a : A ≃ D) (b : B ≃ E) (c : C ≃ F)
    (he : ∀ i j k, ψ (i,j) k = φ (a i,b j) (c k)) : pureCost p ψ ≤ pureCost p φ := by
  let u := leftAct (perm a) * φ
  let v := rightAct (perm b) * u
  have hu : unitVec u := unit_after (left_complete E (perm_complete a)) g
  have hv : unitVec v := unit_after (right_complete A (perm_complete b)) hu
  have h1 := moveA hp (perm_complete a) g (fun _ => hu) (w := fun _ => 1)
    (fun _ => zero_le_one) (fun _ => by simp [u])
  have h2 := moveB hp (perm_complete b) hu (fun _ => hv) (w := fun _ => 1)
    (fun _ => zero_le_one) (fun _ => by simp [v])
  have he' : v * (perm c)ᴴ = ψ := by
    ext ⟨i,j⟩ k
    simp [v,u,perm,leftAct,rightAct,tens,conjTranspose_apply,mul_apply,
      Fintype.sum_prod_type,Matrix.one_apply,apply_ite (starRingEnd ℂ),he]
  have h3 := moveC hp (perm_complete c) hv (fun _ => h) (w := fun _ => 1)
    (fun _ => zero_le_one) (fun _ => by simp [he'])
  simpa using (show ∑ _ : Unit, (1:ℝ)*pureCost p ψ ≤ pureCost p φ from
    h3.trans (by simpa using h2.trans (by simpa using h1)))

theorem reindex_cost (hp : p ∈ Ioc (1:ℝ) 2) {x y : Input} (hr : rename x y) :
    pureCost p x.ψ = pureCost p y.ψ := by
  have side {x y : Input} (h : rename x y) : pureCost p x.ψ ≤ pureCost p y.ψ := by
    obtain ⟨a,b,c,he⟩ := h
    exact permutation_le hp x.unit y.unit a b c he
  exact le_antisymm (side hr) (side (rename_symm hr))

theorem closed_parameter (p : Parameter) : p.val ∈ Ioc (1:ℝ) 2 :=
  ⟨p.property.1,p.property.2.le⟩

def resourceCost (p : Parameter) : Register → ℝ :=
  Quotient.lift (fun x : Input => pureCost p.val x.ψ) (fun _ _ h => reindex_cost (closed_parameter p) h)

theorem resource_bound (p : Parameter) : BoundedGains (resourceCost p) width := by
  constructor
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      change pureCost p.val (productVec x.ψ y.ψ) - pureCost p.val y.ψ ∈ Icc 0 (logSize x)
      rw [pureCost,pureCost,reduced_product]
      exact inc_range (closed_parameter p) (pure_state x.unit) (pure_state y.unit)

def measureE (p : Parameter) := additiveMean (resource_bound p)

theorem measure_bounds (p : Parameter) (x : Register) : 0 ≤ measureE p x ∧ measureE p x ≤ width x :=
  mean_range ((resource_bound p).bounded x)

theorem measure_modulus (p : Parameter) {ψ φ : Triple A B C} (h : unitVec ψ) (g : unitVec φ) :
    |measureE p (reg (pack ψ h)) - measureE p (reg (pack φ g))| ≤
      penalty (bits (Fintype.card (A × B))) (pureDist ψ φ) := by
  apply mean_close (resource_bound p)
  intro z
  induction z using Quotient.inductionOn with
  | _ z => exact pure_modulus (closed_parameter p) h g z.unit

def family (d : Overlap) : Register := reg (pack (records d) (records_unit d.property))

theorem measure_family (d : Overlap) (p : Parameter) : measureE p (family d) = values d p := by
  change mean (difference (resourceCost p) (family d)) = _
  apply mean_constant
  intro y
  induction y using Quotient.inductionOn with
  | _ y => exact pure_increment d.property p.property y.ψ y.unit

theorem measure_independent : LinearIndependent ℝ (fun d p => measureE p (family d)) := by
  simp_rw [measure_family]
  exact values_independent

end Mregs
end
end Reindex

section Moves
/-! A finite local move consists of a complete family of Kraus matrices
and normalized conditional vectors. Kraus refinements may retain every
outcome, including outcomes with probability zero. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

def wire {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (ψ : Triple A B C) (h : unitVec ψ) :=
  reg (pack ψ h)

variable {I : Type} [Fintype I]

inductive LocalMove (w : I → ℝ) : Register → (I → Register) → Prop where
  | first {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {ψ : Triple A B C} {φ : I → Triple D B C} (V : I → Matrix D A ℂ) (hV : Complete V)
      (h : unitVec ψ) (g : ∀ i, unitVec (φ i))
      (he : ∀ i, leftAct (V i) * ψ = √(w i) • φ i) :
      LocalMove w (wire ψ h) (fun i => wire (φ i) (g i))
  | second {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {ψ : Triple A B C} {φ : I → Triple A D C} (V : I → Matrix D B ℂ) (hV : Complete V)
      (h : unitVec ψ) (g : ∀ i, unitVec (φ i))
      (he : ∀ i, rightAct (V i) * ψ = √(w i) • φ i) :
      LocalMove w (wire ψ h) (fun i => wire (φ i) (g i))
  | third {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {ψ : Triple A B C} {φ : I → Triple A B D} (V : I → Matrix D C ℂ) (hV : Complete V)
      (h : unitVec ψ) (g : ∀ i, unitVec (φ i))
      (he : ∀ i, ψ * (V i)ᴴ = √(w i) • φ i) :
      LocalMove w (wire ψ h) (fun i => wire (φ i) (g i))

variable {w : I → ℝ} {x : Register} {u : I → Register}

theorem move_tensor (h : LocalMove w x u) (y : Register) :
    LocalMove w (x+y) (fun i => u i + y) := by
  induction y using Quotient.inductionOn with
  | _ y =>
    cases h with
    | first V hV h g he =>
      exact .first _ (left_complete y.A hV) (unit_product h y.unit)
        (fun i => unit_product (g i) y.unit) (fun i => by rw [prod_left,he,prod_scale])
    | second V hV h g he =>
      exact .second _ (left_complete y.B hV) (unit_product h y.unit)
        (fun i => unit_product (g i) y.unit) (fun i => by rw [prod_right,he,prod_scale])
    | third V hV h g he =>
      exact .third _ (left_complete y.C hV) (unit_product h y.unit)
        (fun i => unit_product (g i) y.unit) (fun i => by rw [prod_last,he,prod_scale])

theorem move_cost (p : Parameter) (hw : ∀ i, 0 ≤ w i) (h : LocalMove w x u) :
    ∑ i, w i * resourceCost p (u i) ≤ resourceCost p x := by
  classical
  cases h with
  | first V hV h g he => exact moveA (closed_parameter p) hV h g hw he
  | second V hV h g he => exact moveB (closed_parameter p) hV h g hw he
  | third V hV h g he => exact moveC (closed_parameter p) hV h g hw he

theorem move_measure (p : Parameter) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (h : LocalMove w x u) : ∑ i, w i * measureE p (u i) ≤ measureE p x := by
  apply mean_average (resource_bound p)
  intro y
  simp only [difference,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ht,one_mul]
  exact sub_le_sub (move_cost p hw (move_tensor h y)) le_rfl

/-- Finite trees with unrestricted classical conditioning. Equality of the
terminal ensembles is expressed by integration against every real function,
so regrouping or forgetting a classical label is immaterial. -/
def average (o : Ensemble Register) (v : Register → ℝ) := ∑ i, o.w i * v (o.state i)

inductive FiniteLOCC : Register → Ensemble Register → Prop where
  | stop (x : Register) (o : Ensemble Register) (h : ∀ v, average o v = v x) : FiniteLOCC x o
  | step {J : Type} [Fintype J] {w : J → ℝ} {x : Register} {u : J → Register}
      (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) (hm : LocalMove w x u)
      (l : J → Ensemble Register) (sub : ∀ j, FiniteLOCC (u j) (l j))
      (o : Ensemble Register) (h : ∀ v, average o v = ∑ j, w j * average (l j) v) :
      FiniteLOCC x o

theorem locc_measure (p : Parameter) {o : Ensemble Register} (h : FiniteLOCC x o) :
    average o (measureE p) ≤ measureE p x := by
  induction h with
  | stop _ _ h => exact (h _).le
  | step hw ht hm l _ o h ih =>
    rw [h]
    exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hw j)).trans
      (move_measure p hw ht hm)

end Mregs
end
end Moves

section GHZ
/-! GHZ normalization by separable feasibility and the increment bounds. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

def halfRoot : ℂ := ↑(√((1:ℝ)/(1+1)))

theorem halfRoot_sq : halfRoot * halfRoot = (1:ℂ)/(1+1) := by
  rw [halfRoot,← Complex.ofReal_mul,← sq,Real.sq_sqrt (by positivity)]
  push_cast
  rfl

theorem halfRoot_real : (starRingEnd ℂ) halfRoot = halfRoot := Complex.conj_ofReal _

def ghzVec : Triple Bool Bool Bool :=
  .of fun i j => if i = (j,j) then halfRoot else 0

def ghzMix : Op Bool Bool :=
  ∑ i : Bool, ((1:ℝ)/(1+1)) • ket (vecMulVec (key i) (star (key i)))

def ghzSpec : Spectrum Bool Bool where
  U := 1
  r i := if i.1 = i.2 then 1/(1+1) else 0
  nn i := by split <;> positivity

theorem ghz_reduced : reduced ghzVec = ghzMix := by
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [reduced,ghzVec,mul_apply,conjTranspose_apply,ghzMix,ket,vec,key,
      vecMulVec_apply,Pi.single_apply,Complex.real_smul,halfRoot_real,halfRoot_sq]

theorem ghz_density : ghzMix = density ghzSpec := by
  rw [density,spect_eq]
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [ghzSpec,ghzMix,ket,vec,key,vecMulVec_apply,Pi.single_apply,
      Complex.real_smul,diagonal_apply]

theorem ghz_unit : unitVec ghzVec := by
  rw [unitVec,ghz_reduced,ghz_density,density,spect_trace]
  norm_num [ghzSpec,Fintype.sum_prod_type]

def ghz := wire ghzVec ghz_unit

theorem ghz_entropy : entropy (expect (reduced ghzVec)) = 1 := by
  have hs := pure_state ghz_unit
  rw [ghz_reduced,ghz_density] at hs ⊢
  rw [entropy_formula hs,shannon]
  have he : bits (1/(1+1)) = -1 := by
    rw [bits,one_div,Real.log_inv,show (1:ℝ)+1=2 by norm_num,neg_div,
      div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  simp only [ghzSpec,Fintype.sum_prod_type,Fintype.sum_bool,ite_true,Bool.true_eq_false,
    Bool.false_eq_true,ite_false,he]
  norm_num

theorem ghz_measure (p : Parameter) : measureE p ghz = 1 := by
  have hp := closed_parameter p
  have hh : Ball p.val (reduced ghzVec) := by
    rw [ghz_reduced,ghzMix]
    exact separable_price hp.1.le (fun i => by simp [key,corr,dotProduct_single])
      (fun i => by simp [key,corr,dotProduct_single]) (fun _ => by positivity) (by norm_num)
  change mean (difference (resourceCost p) ghz) = _
  apply mean_constant
  intro y
  induction y using Quotient.inductionOn with
  | _ y =>
    change pureCost p.val (productVec ghzVec y.ψ) - pureCost p.val y.ψ = 1
    rw [pureCost,pureCost,reduced_product]
    have hr := pure_state ghz_unit
    have he := increment_bounds hp hr (pure_state y.unit)
    rw [feasible_value hp hr hh,ghz_entropy] at he
    exact le_antisymm he.2 he.1

end Mregs
end
end GHZ

section Whole
/-! State-space continuity and whole-output error. The distance on register
classes is an infimum over aligned representatives. Physical comparisons
use the actual vector labels and the entire output density matrix. -/
noncomputable section
open Matrix Real Set Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

def distances (x y : Register) : Set ℝ :=
  insert 1 {t | ∃ (u : Input) (φ : Triple u.A u.B u.C) (h : unitVec φ),
    x = reg u ∧ y = wire φ h ∧ pureDist u.ψ φ = t}

def gap (x y : Register) := sInf (distances x y)

theorem gap_nonneg (x y : Register) : 0 ≤ gap x y := by
  apply le_csInf (s := distances x y) ⟨1,Or.inl rfl⟩
  rintro t (rfl|⟨u,φ,h,_,_,rfl⟩)
  · exact zero_le_one
  · exact Real.sqrt_nonneg _

theorem uniform_measure (p : Parameter) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : Register, width x = width y → gap x y ^ 2 < δ →
      |measureE p y - measureE p x| ≤ ε * (1 + width y) := by
  obtain ⟨d,hd,hh⟩ := penalty_uniform he
  refine ⟨min 1 d,lt_min zero_lt_one hd,?_⟩
  intro x y h hδ
  have hd' := lt_min zero_lt_one hd
  have hg : sInf (distances x y) < √(min 1 d) := by
    exact Real.lt_sqrt_of_sq_lt hδ
  obtain ⟨t,ht,ht'⟩ := exists_lt_of_csInf_lt (show (distances x y).Nonempty from ⟨1,Or.inl rfl⟩) hg
  rcases ht with rfl|⟨u,φ,g,rfl,rfl,rfl⟩
  · nlinarith [Real.sq_sqrt hd'.le,min_le_left (1:ℝ) d]
  have hv : 0 ≤ pureDist u.ψ φ := Real.sqrt_nonneg _
  have hr : pureDist u.ψ φ ^ 2 < d := by
    nlinarith [Real.sq_sqrt hd'.le,min_le_right (1:ℝ) d]
  rw [abs_sub_comm,← h]
  exact (measure_modulus p u.unit g).trans (hh _ _ (width_nonneg (reg u)) hv hr)

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem gap_le {ψ φ : Triple A B C} (h : unitVec ψ) (g : unitVec φ) :
    gap (wire ψ h) (wire φ g) ≤ pureDist ψ φ := by
  apply csInf_le (s := distances (wire ψ h) (wire φ g))
  · refine ⟨0,?_⟩
    rintro _ (rfl|⟨_,_,_,_,_,rfl⟩)
    · exact zero_le_one
    · exact Real.sqrt_nonneg _
  exact Or.inr ⟨pack ψ h,φ,g,rfl,rfl,rfl⟩

open Classical in
def halfTrace (T : Op A B) :=
  if h : T.IsHermitian then (∑ i, |h.eigenvalues i|) / (1+1) else (0:ℝ)

theorem halfTrace_effect {R S : Op A B} (h : State R) (g : State S) {ρ : Obs A B}
    (hn : Normal ρ) : ρ R - ρ S ≤ halfTrace (R-S) := by
  have hd := h.ps.isHermitian.sub g.ps.isHermitian
  let U := hd.eigenvectorUnitary
  let r := hd.eigenvalues
  have he : R-S = spect U r := by rw [spect_eq]; exact hd.spectral_theorem
  have ht : ∑ i, r i = 0 := by
    rw [← spect_trace U,← he,trace_sub,Complex.sub_re,h.tr,g.tr,sub_self]
  have hi (i) : (1+1) * (r i * ρ (proj U i)) ≤ |r i| + r i := by
    have hp := hn.pos _ (proj_psd U i)
    have hq := (expect_bound hn (proj_psd U i)).trans (proj_trace U i).le
    rcases le_total 0 (r i) with hh|hh
    · rw [abs_of_nonneg hh]
      nlinarith
    · rw [abs_of_nonpos hh]
      nlinarith
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,ht,add_zero] at hs
  rw [halfTrace,dite_eq_left hd,← map_sub,show ρ (R-S) = ρ (spect U r) from congrArg ρ he,spect,map_sum,le_div_iff₀' (by norm_num : (0:ℝ) < 1+1)]
  simpa only [map_smul,smul_eq_mul] using hs


structure Batch (A B C : Type) [Fintype A] [Fintype B] [Fintype C] where
  n : ℕ
  w : Fin n → ℝ
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  φ : Fin n → Triple A B C
  unit : ∀ i, unitVec (φ i)

def forget (o : Batch A B C) := ∑ i, o.w i • ket (o.φ i)

def outputList (o : Batch A B C) : Ensemble Register where
  n := o.n
  w := o.w
  state i := wire (o.φ i) (o.unit i)
  nonneg := o.nn
  total := o.total

theorem forget_state (o : Batch A B C) : State (forget o) := by
  refine ⟨posSemidef_sum _ fun i _ => (ket_ps _).smul (o.nn i),?_⟩
  simp only [forget,trace_sum,Complex.re_sum,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    fun i => (whole_state (o.unit i)).tr,mul_one,o.total]

theorem pure_survival {ψ : Triple A B C} (h : unitVec ψ) : expect (ket ψ) (ket ψ) = 1 := by
  change (ket ψ * ket ψ).trace.re = _
  rw [ket_idem (whole_state h),(whole_state h).tr]

theorem batch_overlap (o : Batch A B C) {ψ : Triple A B C} (h : unitVec ψ) :
    ∑ i, o.w i * pureDist (o.φ i) ψ ^ 2 = 1 - expect (ket ψ) (forget o) := by
  have hi (i) : pureDist (o.φ i) ψ ^ 2 = 1 - expect (ket ψ) (ket (o.φ i)) := by
    rw [(pure_distance_split (whole_state (o.unit i)) (whole_state h)).1,
      ← (ket_overlap (o.φ i) ψ).1,trace_mul_comm]
    rfl
  simp only [hi,mul_sub,mul_one,Finset.sum_sub_distrib,o.total,forget,map_sum,map_smul,smul_eq_mul]

theorem whole_output (o : Batch A B C) {ψ : Triple A B C} (h : unitVec ψ) :
    ∑ i, (outputList o).w i * gap ((outputList o).state i) (wire ψ h) ^ 2 ≤
      halfTrace (ket ψ - forget o) := by
  have he := halfTrace_effect (whole_state h) (forget_state o) (state_normal (whole_state h))
  rw [pure_survival h,← batch_overlap o h] at he
  apply le_trans _ he
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gap_nonneg _ _)
    (gap_le (o.unit i) h) 2) (o.nn i)

end Mregs
end
end Whole

section Measures
/-! Global additive measures, including weak limits of output laws on a
fixed format. A law is specified by its expectations. -/
noncomputable section
open Matrix Real Set Filter Topology MeasureTheory
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

abbrev Vectors (A B C : Type) [Fintype A] [Fintype B] [Fintype C] :=
  {ψ : Triple A B C // unitVec ψ}

def testable (f : Vectors A B C → ℝ) : Prop :=
  (∃ k, ∀ ψ, |f ψ| ≤ k) ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ ψ φ : Vectors A B C, pureDist ψ.val φ.val < δ → |f ψ - f φ| ≤ ε

def batchEval (o : Batch A B C) (f : Vectors A B C → ℝ) :=
  ∑ i, o.w i * f ⟨o.φ i,o.unit i⟩

/-- Pure-outcome laws in the weak closure of finite LOCC. All tolerances
refer to a common finite tree for each finite list of test functions. -/
def PureLOCC (x : Register) (L : (Vectors A B C → ℝ) → ℝ) : Prop :=
  ∀ s : Finset (Vectors A B C → ℝ), (∀ f ∈ s, testable f) →
    ∀ ε : ℝ, 0 < ε → ∃ o : Batch A B C, FiniteLOCC x (outputList o) ∧
      ∀ f ∈ s, |L f - batchEval o f| < ε

theorem finite_law {x : Register} {o : Batch A B C} (h : FiniteLOCC x (outputList o)) :
    PureLOCC x (batchEval o) := by
  intro s _ ε hε
  exact ⟨o,h,fun f _ => by simpa⟩

def readE (p : Parameter) (ψ : Vectors A B C) := measureE p (wire ψ.val ψ.property)

theorem testable_measure (p : Parameter) : testable (readE (A := A) (B := B) (C := C) p) := by
  let k := bits (Fintype.card (A × B))
  constructor
  · refine ⟨k,fun ψ => ?_⟩
    have he := measure_bounds p (wire ψ.val ψ.property)
    exact (abs_of_nonneg he.1).le.trans he.2
  · intro ε he
    obtain ⟨d,hd,hh⟩ := Metric.continuousAt_iff.mp
      ((penalty_continuous k).continuousAt (x := 0)) ε he
    refine ⟨d,hd,fun ψ φ h => ?_⟩
    have ht : 0 ≤ pureDist ψ.val φ.val := Real.sqrt_nonneg _
    have hu := hh (x := pureDist ψ.val φ.val) (by simpa [Real.dist_eq,abs_of_nonneg ht])
    have h0 : penalty k 0 = 0 := by simp [penalty,bits]
    rw [Real.dist_eq,h0,sub_zero] at hu
    exact (measure_modulus p ψ.property φ.property).trans ((le_abs_self _).trans hu.le)

theorem average_limit (p : Parameter) {x : Register} {L : (Vectors A B C → ℝ) → ℝ}
    (h : PureLOCC x L) : L (readE p) ≤ measureE p x := by
  classical
  let f := readE (A := A) (B := B) (C := C) p
  by_contra! hg
  obtain ⟨o,ho,hf⟩ := h {f} (by simpa [f] using testable_measure (A := A) (B := B) (C := C) p)
    (L f - measureE p x) (sub_pos.mpr hg)
  have hs : batchEval o f ≤ measureE p x := locc_measure p ho
  have he := (le_abs_self _).trans_lt (hf f (Finset.mem_singleton_self f))
  linarith only [hs,he]

/-- Probability-space formulation of the average bound. -/
theorem average_integral (p : Parameter) {x : Register} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ψ : Ω → Vectors A B C)
    (h : PureLOCC x (fun f => ∫ i, f (ψ i) ∂μ)) :
    (∫ i, readE p (ψ i) ∂μ) ≤ measureE p x := average_limit p h

theorem uniform_E (p : Parameter) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] (ψ φ : Vectors A B C),
      pureDist ψ.val φ.val < δ →
      |readE p ψ - readE p φ| ≤ ε * (1 + bits (Fintype.card (A × B))) := by
  obtain ⟨d,hd,hh⟩ := penalty_uniform he
  refine ⟨√d,Real.sqrt_pos_of_pos hd,?_⟩
  intro A B C _ _ _ _ _ _ ψ φ h
  have ht : 0 ≤ pureDist ψ.val φ.val := Real.sqrt_nonneg _
  exact (measure_modulus p ψ.property φ.property).trans
    (hh _ _ (size_nonneg (pure_state ψ.property)) ht (by nlinarith [Real.sq_sqrt hd.le]))

/-- Fixed-format part of Theorem B. Tensor products, weak closure,
one uniform modulus, GHZ, the family identity and independence. -/
theorem theoremB :
    (∀ p : Parameter, (∀ x y, measureE p (x+y) = measureE p x + measureE p y) ∧
      (∀ x o, FiniteLOCC x o → average o (measureE p) ≤ measureE p x) ∧
      (∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B]
        [DecidableEq C] (x : Register) (L : (Vectors A B C → ℝ) → ℝ), PureLOCC x L →
          L (readE p) ≤ measureE p x) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
          [DecidableEq B] [DecidableEq C] (ψ φ : Vectors A B C),
          pureDist ψ.val φ.val < δ →
          |readE p ψ - readE p φ| ≤ ε * (1 + bits (Fintype.card (A × B)))) ∧
      measureE p ghz = 1 ∧ ∀ d, measureE p (family d) = values d p) ∧
    LinearIndependent ℝ (fun d p => measureE p (family d)) := by
  refine ⟨fun p => ⟨map_add _,fun _ _ => locc_measure p,?_,fun _ => uniform_E p,
    ghz_measure p,fun d => measure_family d p⟩,measure_independent⟩
  intro A B C _ _ _ _ _ _ x L
  exact average_limit p

end Mregs
end
end Measures

section Teleport
/-! The four Bell measurement operators and conditional Pauli corrections
for one qubit. The local spectator index can have any finite dimension. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

abbrev Outcomes := Bool × Bool

def pauli (j : Outcomes) : Matrix Bool Bool ℂ :=
  .of fun r t => if r = (t ^^ j.1) then (if t && j.2 then -1 else 1) else 0

def bra (j : Outcomes) (t r : Bool) := halfRoot * pauli j r t

def bellRead (A : Type) [DecidableEq A] (j : Outcomes) : Matrix A ((A × Bool) × Bool) ℂ :=
  .of fun i k => if i=k.1.1 then bra j k.1.2 k.2 else 0

def correct (A : Type) [DecidableEq A] (j : Outcomes) := rightAct (A := A) (pauli j)

def quarter : ℝ := ((1:ℝ)/(1+1))^2

theorem quarter_pos : 0 ≤ quarter := sq_nonneg _

theorem quarters : ∑ _j : Outcomes, quarter = 1 := by norm_num [quarter,Outcomes]

theorem quarter_root : ((√quarter : ℝ) : ℂ) = halfRoot * halfRoot := by
  rw [quarter,Real.sqrt_sq (by positivity),halfRoot_sq]
  push_cast
  rfl

theorem pauli_real (j : Outcomes) (x y : Bool) : (starRingEnd ℂ) (pauli j x y) = pauli j x y := by
  simp [pauli,apply_ite (starRingEnd ℂ)]

theorem bra_real (j : Outcomes) (x y : Bool) : (starRingEnd ℂ) (bra j x y) = bra j x y := by
  rw [bra,map_mul,halfRoot_real,pauli_real]

theorem pauli_unit (j : Outcomes) : (pauli j)ᴴ * pauli j = 1 ∧ pauli j * (pauli j)ᴴ = 1 := by
  rcases j with ⟨x,y⟩
  constructor <;> ext i k <;> cases x <;> cases y <;> cases i <;> cases k <;>
    norm_num [pauli,mul_apply,conjTranspose_apply,Matrix.one_apply]

theorem bra_total (a b c d : Bool) :
    ∑ j, (starRingEnd ℂ) (bra j a b) * bra j c d =
      if (a,b) = (c,d) then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Fintype.sum_prod_type,bra_real,bra,pauli,halfRoot_real,halfRoot_sq]

theorem read_complete : Complete (bellRead A) := by
  unfold Complete
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩
  rw [Matrix.sum_apply,Matrix.one_apply]
  by_cases ha : a = x
  · subst x
    simpa [bellRead,mul_apply,conjTranspose_apply,apply_ite (starRingEnd ℂ)]
      using bra_total b c y z
  · simp [bellRead,mul_apply,conjTranspose_apply,apply_ite (starRingEnd ℂ),ha,Ne.symm ha]

theorem correct_unit (j : Outcomes) :
    (correct A j)ᴴ * correct A j = 1 ∧ correct A j * (correct A j)ᴴ = 1 := by
  simp only [correct,rightAct,tens_star,tens_mul,conjTranspose_one,Matrix.one_mul,
    (pauli_unit j).1,(pauli_unit j).2,tens_id,and_self]

theorem deterministic {x y : Register} (p : Parameter)
    (h : LocalMove (fun _ : Unit => 1) x (fun _ => y)) : measureE p y ≤ measureE p x := by
  simpa using move_measure p (fun _ => zero_le_one) (by simp) h

theorem four_way (p : Parameter) {x y : Register} {u : Outcomes → Register}
    (h : LocalMove (fun _ => quarter) x u) (g : ∀ j, measureE p y ≤ measureE p (u j)) :
    measureE p y ≤ measureE p x := by
  apply le_trans _ (move_measure p (fun _ => quarter_pos) quarters h)
  have he := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (g j) quarter_pos
  rwa [← Finset.sum_mul,quarters,one_mul] at he


omit [Fintype A] [DecidableEq B] in
theorem single_complete {K : Matrix B A ℂ} (hK : Kᴴ * K = 1) :
    Complete (fun _ : Unit => K) := by simpa [Complete] using hK

theorem restoreA {V : Matrix A A ℂ} (h : Vᴴ * V = 1) (g : V * Vᴴ = 1) (p : Parameter)
    {ψ : Triple A B C} (hψ : unitVec ψ) :
    ∃ ht : unitVec (leftAct V * ψ),
      measureE p (wire ψ hψ) ≤ measureE p (wire (leftAct V * ψ) ht) := by
  have hh := unit_after (left_complete B (single_complete h)) hψ
  refine ⟨hh,deterministic p (.first (fun _ => Vᴴ) (single_complete ?_) hh
    (fun _ => hψ) (fun _ => ?_))⟩
  · rwa [conjTranspose_conjTranspose]
  · rw [← Matrix.mul_assoc,leftAct,leftAct,tens_mul,h,Matrix.one_mul,tens_id,Matrix.one_mul,
      Real.sqrt_one,one_smul]

theorem restoreB {V : Matrix B B ℂ} (h : Vᴴ * V = 1) (g : V * Vᴴ = 1) (p : Parameter)
    {ψ : Triple A B C} (hψ : unitVec ψ) :
    ∃ ht : unitVec (rightAct V * ψ),
      measureE p (wire ψ hψ) ≤ measureE p (wire (rightAct V * ψ) ht) := by
  have hh := unit_after (right_complete A (single_complete h)) hψ
  refine ⟨hh,deterministic p (.second (fun _ => Vᴴ) (single_complete ?_) hh
    (fun _ => hψ) (fun _ => ?_))⟩
  · rwa [conjTranspose_conjTranspose]
  · rw [← Matrix.mul_assoc,rightAct,rightAct,tens_mul,h,Matrix.one_mul,tens_id,Matrix.one_mul,
      Real.sqrt_one,one_smul]

theorem restoreC {V : Matrix C C ℂ} (h : Vᴴ * V = 1) (g : V * Vᴴ = 1) (p : Parameter)
    {ψ : Triple A B C} (hψ : unitVec ψ) :
    ∃ ht : unitVec (ψ * Vᴴ),
      measureE p (wire ψ hψ) ≤ measureE p (wire (ψ * Vᴴ) ht) := by
  have hh : unitVec (ψ * Vᴴ) := by
    rw [unitVec,reduced,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc ψ,h,Matrix.mul_one]
    exact hψ
  refine ⟨hh,deterministic p (.third (fun _ => Vᴴ) (single_complete ?_) hh
    (fun _ => hψ) (fun _ => ?_))⟩
  · rwa [conjTranspose_conjTranspose]
  · rw [conjTranspose_conjTranspose,Matrix.mul_assoc,h,Matrix.mul_one,Real.sqrt_one,one_smul]

end Mregs
end
end Teleport

section Links
/-! The three actual Bell resources and register conventions for a moving qubit. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def abVec : Triple Bool Bool Unit := .of fun i _ => if i.1=i.2 then halfRoot else 0
def acVec : Triple Bool Unit Bool := .of fun i j => if i.1=j then halfRoot else 0
def bcVec : Triple Unit Bool Bool := .of fun i j => if i.2=j then halfRoot else 0

theorem abUnit : unitVec abVec := by
  norm_num [unitVec,reduced,trace,diag_apply,mul_apply,conjTranspose_apply,abVec,
    Fintype.sum_prod_type,halfRoot_real,halfRoot_sq]

theorem acUnit : unitVec acVec := by
  norm_num [unitVec,reduced,trace,diag_apply,mul_apply,conjTranspose_apply,acVec,
    Fintype.sum_prod_type,halfRoot_real,halfRoot_sq]

theorem bcUnit : unitVec bcVec := by
  norm_num [unitVec,reduced,trace,diag_apply,mul_apply,conjTranspose_apply,bcVec,
    Fintype.sum_prod_type,halfRoot_real,halfRoot_sq]

def pairAB := wire abVec abUnit
def pairAC := wire acVec acUnit
def pairBC := wire bcVec bcUnit

def attachAB (ψ : Triple A B C) : Triple (A × Bool) (B × Bool) C :=
  .of fun i j => ψ (i.1.1,i.2.1) j * (if i.1.2=i.2.2 then halfRoot else 0)

def attachAC (ψ : Triple A B C) : Triple (A × Bool) B (C × Bool) :=
  .of fun i j => ψ (i.1.1,i.2) j.1 * (if i.1.2=j.2 then halfRoot else 0)

def attachBC (ψ : Triple A B C) : Triple A (B × Bool) (C × Bool) :=
  .of fun i j => ψ (i.1,i.2.1) j.1 * (if i.2.2=j.2 then halfRoot else 0)

variable {ψ : Triple A B C}

theorem supplyAB (h : unitVec ψ) :
    ∃ g : unitVec (attachAB ψ), wire (attachAB ψ) g = wire ψ h + pairAB := by
  have hg : unitVec (attachAB ψ) := by
    simpa only [unitVec,reduced,trace,diag_apply,mul_apply,conjTranspose_apply,productVec,of_apply,
      attachAB,abVec,Fintype.sum_prod_type,Fintype.sum_unique] using unit_product h abUnit
  refine ⟨hg,?_⟩
  apply reg_sound (x := pack _ hg) (y := productInput (pack _ h) (pack _ abUnit))
  exact ⟨Equiv.refl _,Equiv.refl _,(Equiv.prodPUnit _).symm,fun _ _ _ => rfl⟩

theorem supplyAC (h : unitVec ψ) :
    ∃ g : unitVec (attachAC ψ), wire (attachAC ψ) g = wire ψ h + pairAC := by
  have hg : unitVec (attachAC ψ) := by
    simpa only [unitVec,reduced,trace,diag_apply,mul_apply,conjTranspose_apply,productVec,of_apply,
      attachAC,acVec,Fintype.sum_prod_type,Fintype.sum_unique] using unit_product h acUnit
  refine ⟨hg,?_⟩
  apply reg_sound (x := pack _ hg) (y := productInput (pack _ h) (pack _ acUnit))
  exact ⟨Equiv.refl _,(Equiv.prodPUnit _).symm,Equiv.refl _,fun _ _ _ => rfl⟩

theorem supplyBC (h : unitVec ψ) :
    ∃ g : unitVec (attachBC ψ), wire (attachBC ψ) g = wire ψ h + pairBC := by
  have hg : unitVec (attachBC ψ) := by
    simpa only [unitVec,reduced,trace,diag_apply,mul_apply,conjTranspose_apply,productVec,of_apply,
      attachBC,bcVec,Fintype.sum_prod_type,Fintype.sum_unique] using unit_product h bcUnit
  refine ⟨hg,?_⟩
  apply reg_sound (x := pack _ hg) (y := productInput (pack _ h) (pack _ bcUnit))
  exact ⟨(Equiv.prodPUnit _).symm,Equiv.refl _,Equiv.refl _,fun _ _ _ => rfl⟩

abbrev Payload (A B C : Type) := A → B → C → Bool → ℂ

def atA (m : Payload A B C) : Triple (A × Bool) B C := .of fun i j => m i.1.1 i.2 j i.1.2
def atB (m : Payload A B C) : Triple A (B × Bool) C := .of fun i j => m i.1 i.2.1 j i.2.2
def atC (m : Payload A B C) : Triple A B (C × Bool) := .of fun i j => m i.1 i.2 j.1 j.2

omit [Fintype C] [DecidableEq C] in
theorem transferAB (m : Payload A B C) (j : Outcomes) :
    leftAct (bellRead A j) * attachAB (atA m) =
      √quarter • (rightAct (correct B j) * atB m) := by
  ext ⟨a,b,r⟩ c
  cases r <;> simp [leftAct,rightAct,correct,tens,Matrix.one_apply,Matrix.smul_apply,Complex.real_smul,
    quarter_root,bellRead,bra,attachAB,atA,atB,mul_apply,Fintype.sum_prod_type] <;>
  ring


omit [Fintype C] [DecidableEq C] in
theorem transferBA (m : Payload A B C) (j : Outcomes) :
    rightAct (bellRead B j) * attachAB (atB m) =
      √quarter • (leftAct (correct A j) * atA m) := by
  ext ⟨⟨a,r⟩,b⟩ c
  cases r <;> simp [leftAct,rightAct,correct,tens,Matrix.one_apply,Matrix.smul_apply,Complex.real_smul,
    quarter_root,bellRead,bra,attachAB,atB,atA,mul_apply,Fintype.sum_prod_type] <;>
    ring

theorem transferAC (m : Payload A B C) (j : Outcomes) :
    leftAct (bellRead A j) * attachAC (atA m) =
      √quarter • (atC m * (correct C j)ᴴ) := by
  ext ⟨a,b⟩ ⟨c,r⟩
  cases r <;> simp [leftAct,rightAct,correct,tens,Matrix.one_apply,Matrix.smul_apply,Complex.real_smul,
    quarter_root,bellRead,bra,attachAC,atA,atC,mul_apply,Fintype.sum_prod_type,
    conjTranspose_apply,apply_ite (starRingEnd ℂ),pauli_real] <;>
    ring

theorem transferCA (m : Payload A B C) (j : Outcomes) :
    attachAC (atC m) * (bellRead C j)ᴴ =
      √quarter • (leftAct (correct A j) * atA m) := by
  ext ⟨⟨a,r⟩,b⟩ c
  cases r <;> simp [leftAct,rightAct,correct,tens,Matrix.one_apply,Matrix.smul_apply,Complex.real_smul,
    quarter_root,bellRead,bra,attachAC,atC,atA,mul_apply,Fintype.sum_prod_type,
    conjTranspose_apply,apply_ite (starRingEnd ℂ),pauli_real,halfRoot_real] <;>
    ring

theorem transferBC (m : Payload A B C) (j : Outcomes) :
    rightAct (bellRead B j) * attachBC (atB m) =
      √quarter • (atC m * (correct C j)ᴴ) := by
  ext ⟨a,b⟩ ⟨c,r⟩
  cases r <;> simp [rightAct,correct,tens,Matrix.one_apply,Matrix.smul_apply,Complex.real_smul,
    quarter_root,bellRead,bra,attachBC,atB,atC,mul_apply,Fintype.sum_prod_type,
    conjTranspose_apply,apply_ite (starRingEnd ℂ),pauli_real] <;>
    ring

theorem transferCB (m : Payload A B C) (j : Outcomes) :
    attachBC (atC m) * (bellRead C j)ᴴ =
      √quarter • (rightAct (correct B j) * atB m) := by
  ext ⟨a,b,r⟩ c
  cases r <;> simp [rightAct,correct,tens,Matrix.one_apply,Matrix.smul_apply,Complex.real_smul,
    quarter_root,bellRead,bra,attachBC,atC,atB,mul_apply,Fintype.sum_prod_type,
    conjTranspose_apply,apply_ite (starRingEnd ℂ),pauli_real,halfRoot_real] <;>
    ring

end Mregs
end
end Links

section Transfer
/-! Direct estimates for all six directions of quantum communication. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem sendAB (p : Parameter) {m : Payload A B C} (h : unitVec (atA m))
    (g : unitVec (atB m)) :
    measureE p (wire (atB m) g) ≤ measureE p (wire (atA m) h + pairAB) := by
  obtain ⟨hs,he⟩ := supplyAB h
  rw [← he]
  choose hu hv using fun j => restoreB (correct_unit (A := B) j).1 (correct_unit j).2 p g
  exact four_way p (.first _ read_complete hs hu (transferAB m)) hv

theorem sendBA (p : Parameter) {m : Payload A B C} (h : unitVec (atB m))
    (g : unitVec (atA m)) :
    measureE p (wire (atA m) g) ≤ measureE p (wire (atB m) h + pairAB) := by
  obtain ⟨hs,he⟩ := supplyAB h
  rw [← he]
  choose hu hv using fun j => restoreA (correct_unit (A := A) j).1 (correct_unit j).2 p g
  exact four_way p (.second _ read_complete hs hu (transferBA m)) hv

theorem sendAC (p : Parameter) {m : Payload A B C} (h : unitVec (atA m))
    (g : unitVec (atC m)) :
    measureE p (wire (atC m) g) ≤ measureE p (wire (atA m) h + pairAC) := by
  obtain ⟨hs,he⟩ := supplyAC h
  rw [← he]
  choose hu hv using fun j => restoreC (correct_unit (A := C) j).1 (correct_unit j).2 p g
  exact four_way p (.first _ read_complete hs hu (transferAC m)) hv

theorem sendCA (p : Parameter) {m : Payload A B C} (h : unitVec (atC m))
    (g : unitVec (atA m)) :
    measureE p (wire (atA m) g) ≤ measureE p (wire (atC m) h + pairAC) := by
  obtain ⟨hs,he⟩ := supplyAC h
  rw [← he]
  choose hu hv using fun j => restoreA (correct_unit (A := A) j).1 (correct_unit j).2 p g
  exact four_way p (.third _ read_complete hs hu (transferCA m)) hv

theorem sendBC (p : Parameter) {m : Payload A B C} (h : unitVec (atB m))
    (g : unitVec (atC m)) :
    measureE p (wire (atC m) g) ≤ measureE p (wire (atB m) h + pairBC) := by
  obtain ⟨hs,he⟩ := supplyBC h
  rw [← he]
  choose hu hv using fun j => restoreC (correct_unit (A := C) j).1 (correct_unit j).2 p g
  exact four_way p (.second _ read_complete hs hu (transferBC m)) hv

theorem sendCB (p : Parameter) {m : Payload A B C} (h : unitVec (atC m))
    (g : unitVec (atB m)) :
    measureE p (wire (atB m) g) ≤ measureE p (wire (atC m) h + pairBC) := by
  obtain ⟨hs,he⟩ := supplyBC h
  rw [← he]
  choose hu hv using fun j => restoreB (correct_unit (A := B) j).1 (correct_unit j).2 p g
  exact four_way p (.third _ read_complete hs hu (transferCB m)) hv

def threeLinks := pairAB + pairAC + pairBC

inductive Send : Register → Register → Prop where
  | fromAtoB {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      (m : Payload A B C) (h : unitVec (atA m)) (g : unitVec (atB m)) :
      Send (wire (atA m) h) (wire (atB m) g)
  | fromBtoA {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      (m : Payload A B C) (h : unitVec (atB m)) (g : unitVec (atA m)) :
      Send (wire (atB m) h) (wire (atA m) g)
  | fromAtoC {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      (m : Payload A B C) (h : unitVec (atA m)) (g : unitVec (atC m)) :
      Send (wire (atA m) h) (wire (atC m) g)
  | fromCtoA {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      (m : Payload A B C) (h : unitVec (atC m)) (g : unitVec (atA m)) :
      Send (wire (atC m) h) (wire (atA m) g)
  | fromBtoC {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      (m : Payload A B C) (h : unitVec (atB m)) (g : unitVec (atC m)) :
      Send (wire (atB m) h) (wire (atC m) g)
  | fromCtoB {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      (m : Payload A B C) (h : unitVec (atC m)) (g : unitVec (atB m)) :
      Send (wire (atC m) h) (wire (atB m) g)

theorem send_bound (p : Parameter) {x y : Register} (h : Send x y) :
    measureE p y ≤ measureE p x + measureE p threeLinks := by
  rw [threeLinks,map_add,map_add]
  have ha := (measure_bounds p pairAB).1
  have hb := (measure_bounds p pairAC).1
  have hc := (measure_bounds p pairBC).1
  cases h with
  | fromAtoB m h g =>
    apply (sendAB p h g).trans
    rw [map_add]
    linarith only [ha,hb,hc]
  | fromBtoA m h g =>
    apply (sendBA p h g).trans
    rw [map_add]
    linarith only [ha,hb,hc]
  | fromAtoC m h g =>
    apply (sendAC p h g).trans
    rw [map_add]
    linarith only [ha,hb,hc]
  | fromCtoA m h g =>
    apply (sendCA p h g).trans
    rw [map_add]
    linarith only [ha,hb,hc]
  | fromBtoC m h g =>
    apply (sendBC p h g).trans
    rw [map_add]
    linarith only [ha,hb,hc]
  | fromCtoB m h g =>
    apply (sendCB p h g).trans
    rw [map_add]
    linarith only [ha,hb,hc]

end Mregs
end
end Transfer

section Network
/-! Finite adaptive protocols, with a worst-case qubit allowance.
The classical transcript can control each later operation and each route. -/
noncomputable section
open Matrix Real Set Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

inductive Network : ℕ → Register → Ensemble Register → Prop where
  | classicalPart {x : Register} {o : Ensemble Register} (q : ℕ) (h : FiniteLOCC x o) :
      Network q x o
  | send {q : ℕ} {x y : Register} {o : Ensemble Register} (h : Send x y) (tail : Network q y o) :
      Network (q+1) x o
  | step {J : Type} [Fintype J] {q : ℕ} {w : J → ℝ} {x : Register} {u : J → Register}
      (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) (hm : LocalMove w x u)
      (l : J → Ensemble Register) (sub : ∀ j, Network q (u j) (l j))
      (o : Ensemble Register) (h : ∀ v, average o v = ∑ j, w j * average (l j) v) :
      Network q x o

theorem network_bound (p : Parameter) {q : ℕ} {x : Register} {o : Ensemble Register}
    (h : Network q x o) : average o (measureE p) ≤ measureE p x + q * measureE p threeLinks := by
  induction h with
  | classicalPart q h =>
    exact (locc_measure p h).trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (measure_bounds p threeLinks).1))
  | send h _ ih =>
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [send_bound p h,ih]
  | step hw ht hm l _ o he ih =>
    rw [he]
    apply (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i) (hw i)).trans
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ht,one_mul]
    exact add_le_add (move_measure p hw ht hm) le_rfl

def links : Fin 3 → Register := ![pairAB,pairAC,pairBC]

theorem equal_allowance (q : ℕ) : bundle links (fun _ => q) = q • threeLinks := by
  simp [bundle,Fin.sum_univ_succ,links,threeLinks,add_assoc]

/-- The allowance overestimates a q-qubit protocol by keeping q Bell pairs
on each link. This permits every adaptive choice of route. -/
def assisted : Scenario Register where
  size := width
  positive := width_nonneg
  dist := gap
  pair := links
  permits z o := ∃ (x : Register) (q : ℕ), z = x + q • threeLinks ∧ Network q x o

theorem good_E (p : Parameter) : Good assisted (measureE p) := by
  refine ⟨measure_bounds p,?_,fun _ => uniform_measure p⟩
  rintro _ o ⟨x,q,rfl,h⟩
  rw [map_add,map_nsmul,nsmul_eq_mul]
  exact network_bound p h

/-- Closure in trace distance on exactly the designated registers. -/
def Reachable (q : ℕ) (x : Register) (u : Input) (Ω : Op (u.A × u.B) u.C) : Prop :=
  State Ω ∧ ∀ η : ℝ, 0 < η → ∃ o : Batch u.A u.B u.C,
    Network q x (outputList o) ∧ halfTrace (Ω - forget o) ≤ η

def physicalError (q : ℕ) (x y : Register) (ε : ℝ) : Prop :=
  ∃ (u : Input) (_ : reg u = y) (Ω : Op (u.A × u.B) u.C),
    Reachable q x u Ω ∧ halfTrace (ket u.ψ - Ω) ≤ ε

theorem finite_target (q : ℕ) (x : Register) (u : Input) (o : Batch u.A u.B u.C)
    (h : Network q x (outputList o)) (ε : ℝ) (he : halfTrace (ket u.ψ - forget o) ≤ ε) :
    physicalError q x (reg u) ε := by
  refine ⟨u,rfl,forget o,⟨forget_state _,fun η hη => ⟨o,h,?_⟩⟩,he⟩
  rw [sub_self]
  have hz := (isHermitian_zero (n := (u.A × u.B) × u.C) (α := ℂ))
  rw [halfTrace,dite_eq_left hz]
  have hs : spect hz.eigenvectorUnitary hz.eigenvalues = 0 := by
    rw [spect_eq]; exact hz.spectral_theorem.symm
  have hv (i) : hz.eigenvalues i = 0 := by
    rw [← spect_probs hz.eigenvectorUnitary hz.eigenvalues i,hs]
    simp [expect]
  simpa only [hv,abs_zero,Finset.sum_const_zero,zero_div] using hη.le

theorem approximate_output {q : ℕ} {x y : Register} {ε : ℝ}
    (h : physicalError q x y ε) (η : ℝ) (hη : 0 < η) :
    ∃ o : Ensemble Register, Network q x o ∧ (∀ i, width (o.state i) = width y) ∧
      ∑ i, o.w i * gap (o.state i) y ^ 2 ≤ ε + η := by
  obtain ⟨u,rfl,Ω,⟨hs,hf⟩,he⟩ := h
  obtain ⟨o,ho,hg⟩ := hf η hη
  refine ⟨outputList o,ho,fun i => rfl,?_⟩
  let ρ := expect (ket u.ψ)
  have hn := state_normal (whole_state u.unit)
  have h1 := (halfTrace_effect (whole_state u.unit) hs hn).trans he
  have h2 := (halfTrace_effect hs (forget_state o) hn).trans hg
  rw [pure_survival u.unit] at h1
  have hx : 1 - ρ (forget o) ≤ ε + η := by
    unfold ρ; linarith only [h1,h2]
  unfold ρ at hx
  rw [← batch_overlap o u.unit] at hx
  apply le_trans _ hx
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (gap_nonneg _ _) (gap_le (o.unit i) u.unit) 2) (o.nn i)

/-- On each leg the half trace norm of the whole output error tends to zero.
The number of qubits, including all possible routes, is sublinear. -/
def PhysicalArrow (n : ℕ → ℕ) (src dst : ℕ → Register) : Prop :=
  ∃ (q : ℕ → ℕ) (ε : ℕ → ℝ),
    Tendsto (fun j => (q j : ℝ) / n j) atTop (𝓝 0) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ j, physicalError (q j) (src j) (dst j) (ε j)

theorem arrow_bridge {n : ℕ → ℕ} {src dst : ℕ → Register} (h : PhysicalArrow n src dst) :
    Arrow assisted n src dst := by
  obtain ⟨q,ε,hq,he,hf⟩ := h
  apply closure_arrow (q := fun j _ => q j) (fun _ => hq) he
  intro j η hη
  obtain ⟨o,ho,hs,ht⟩ := approximate_output (hf j) η hη
  exact ⟨o,⟨src j,q j,congrArg (src j + ·) (equal_allowance _),ho⟩,hs,ht⟩


variable {k : ℕ}

def Reversible (g : Fin k → Register) (ψ : Register) (x y : Fin k → ℝ) : Prop :=
  (0 ≤ x ∧ 0 ≤ y) ∧
  (∃ (n : ℕ → ℕ) (a b : ℕ → Fin k → ℕ),
    Tendsto n atTop atTop ∧ Rates n a x ∧ Rates n b y ∧
    PhysicalArrow n (fun j => n j • ψ + bundle g (b j)) (fun j => bundle g (a j))) ∧
  (∃ (m : ℕ → ℕ) (a b : ℕ → Fin k → ℕ),
    Tendsto m atTop atTop ∧ Rates m a x ∧ Rates m b y ∧
    PhysicalArrow m (fun j => bundle g (a j)) (fun j => m j • ψ + bundle g (b j)))

def GeneratesFamily (g : Fin k → Register) (d : Overlap) := ∃ x y, Reversible g (family d) x y

theorem exchange_bridge {g : Fin k → Register} {ψ : Register} {x y : Fin k → ℝ}
    (h : Reversible g ψ x y) : Exchange assisted g ψ x y := by
  obtain ⟨hn,⟨n,a,b,hl,ha,hb,hf⟩,⟨m,c,d,hm,hc,hd,hr⟩⟩ := h
  exact ⟨hn,⟨n,a,b,hl,ha,hb,arrow_bridge hf⟩,⟨m,c,d,hm,hc,hd,arrow_bridge hr⟩⟩

theorem physical_balance {g : Fin k → Register} {ψ : Register} {x y : Fin k → ℝ}
    (h : Reversible g ψ x y) (p : Parameter) :
    measureE p ψ = ∑ i, (x i - y i) * measureE p (g i) :=
  balance (good_E p) (exchange_bridge h)

theorem generation_bridge {g : Fin k → Register} {d : Overlap} (h : GeneratesFamily g d) :
    Generates assisted g (family d) := by
  obtain ⟨x,y,h⟩ := h
  exact ⟨x,y,exchange_bridge h⟩

/-- Gross-rate case of Theorem A with separate block sequences and arbitrary registers on the list. -/
theorem theoremA (g : Fin k → Register) :
    Finite {d // GeneratesFamily g d} ∧ Nat.card {d // GeneratesFamily g d} ≤ k := by
  obtain ⟨hf,hc⟩ := profile_count g family measureE good_E measure_family
  let ι : {d // GeneratesFamily g d} → {d // Generates assisted g (family d)} :=
    fun d => ⟨d.val,generation_bridge d.property⟩
  have hi : Function.Injective ι := fun _ _ he => Subtype.ext (congrArg (fun z : {d // Generates assisted g (family d)} => z.val) he)
  exact ⟨Finite.of_injective ι hi,(Nat.card_le_card_of_injective ι hi).trans hc⟩

theorem theoremA_test (g : Fin k → Register) :
    ∃ i : Fin (k+1), ¬ GeneratesFamily g (testPoint i) := by
  obtain ⟨i,hi⟩ := missed_testPoint g family measureE good_E measure_family
  exact ⟨i,fun hg => hi (generation_bridge hg)⟩

end Mregs
end
end Network

section Choi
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
end
end Choi

section LocalMap
/-! Matrix entries of a local completely positive map on the full density
operator. The untouched coordinates may be entangled with the acted-on one. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

def onA (Φ : Channel A D) (T : Joint A B C) : Joint D B C :=
  .of fun i j => Φ (.of fun a b => T ((a,i.1.2),i.2) ((b,j.1.2),j.2)) i.1.1 j.1.1
def onB (Φ : Channel B D) (T : Joint A B C) : Joint A D C :=
  .of fun i j => Φ (.of fun a b => T ((i.1.1,a),i.2) ((j.1.1,b),j.2)) i.1.2 j.1.2
def onC (Φ : Channel C D) (T : Joint A B C) : Joint A B D :=
  .of fun i j => Φ (.of fun a b => T (i.1,a) (j.1,b)) i.2 j.2

def conjug (K : Matrix D C ℂ) : Matrix D C ℂ := Kᴴᵀ

omit [DecidableEq D] [Fintype C] in
theorem conjug_complete {K : I → Matrix D C ℂ} (h : Complete K) :
    Complete (fun i => conjug (K i)) := by
  have hh := congrArg transpose (show ∑ i, (K i)ᴴ * K i = 1 from h)
  rw [transpose_sum,transpose_one] at hh
  unfold Complete
  have he (i) : (conjug (K i))ᴴ = (K i)ᵀ := by ext; simp [conjug]
  simp only [he]
  simpa only [transpose_mul,conjug] using hh

omit [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] in
theorem push_outer (K : Matrix D A ℂ) (x y : A → ℂ) :
    pushOp K (vecMulVec x (star y)) = vecMulVec (K *ᵥ x) (star (K *ᵥ y)) := by
  rw [push_apply,mul_vecMulVec,vecMulVec_mul,star_mulVec]

omit [DecidableEq A] [DecidableEq C] [DecidableEq D] [Fintype C] [Fintype D] in
theorem liftA (ψ : Triple A B C) {Φ : Channel A D} {K : I → Matrix D A ℂ}
    (h : ∀ T, Φ T = ∑ i, pushOp (K i) T) :
    onA Φ (ket ψ) = ∑ i, ket (leftAct (K i) * ψ) := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩
  change Φ (vecMulVec (fun u => ψ (u,b) c) (star (fun u => ψ (u,y) z))) a x = _
  rw [h,Matrix.sum_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [push_outer]
  simp [vecMulVec_apply,ket,vec,leftAct,tens,mul_apply,Matrix.one_apply,Fintype.sum_prod_type,
    mulVec,dotProduct]

omit [DecidableEq B] [DecidableEq C] [DecidableEq D] [Fintype C] [Fintype D] in
theorem liftB (ψ : Triple A B C) {Φ : Channel B D} {K : I → Matrix D B ℂ}
    (h : ∀ T, Φ T = ∑ i, pushOp (K i) T) :
    onB Φ (ket ψ) = ∑ i, ket (rightAct (K i) * ψ) := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩
  change Φ (vecMulVec (fun u => ψ (a,u) c) (star (fun u => ψ (x,u) z))) b y = _
  rw [h,Matrix.sum_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [push_outer]
  simp [vecMulVec_apply,ket,vec,rightAct,tens,mul_apply,Matrix.one_apply,Fintype.sum_prod_type,
    mulVec,dotProduct]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [Fintype A] [Fintype B] [Fintype D] in
theorem liftC (ψ : Triple A B C) {Φ : Channel C D} {K : I → Matrix D C ℂ}
    (h : ∀ T, Φ T = ∑ i, pushOp (K i) T) :
    onC Φ (ket ψ) = ∑ i, ket (ψ * (conjug (K i))ᴴ) := by
  ext ⟨a,c⟩ ⟨x,z⟩
  change Φ (vecMulVec (fun u => ψ a u) (star (fun u => ψ x u))) c z = _
  rw [h,Matrix.sum_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [push_outer]
  simp [vecMulVec_apply,ket,vec,conjug,mul_apply,mulVec,dotProduct,mul_comm]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem trace_onA {Φ : J → Channel A D} (h : Operation Φ) (T : Joint A B C) :
    ∑ j, (onA (Φ j) T).trace = T.trace := by
  have he (b : B) (c : C) := h.total (.of fun a a' => T ((a,b),c) ((a',b),c))
  simp only [trace,diag_apply,of_apply] at he
  simp only [onA,trace,diag_apply,of_apply,Fintype.sum_prod_type]
  simp_rw [Finset.sum_comm (γ := D) (α := B)]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := D) (α := C),Finset.sum_comm (γ := J) (α := C)]
  simp only [he]
  rw [Finset.sum_comm (γ := A)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm


omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem trace_onB {Φ : J → Channel B D} (h : Operation Φ) (T : Joint A B C) :
    ∑ j, (onB (Φ j) T).trace = T.trace := by
  have he (a : A) (c : C) := h.total (.of fun b b' => T ((a,b),c) ((a,b'),c))
  simp only [trace,diag_apply,of_apply] at he
  simp only [onB,trace,diag_apply,of_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := D) (α := C),Finset.sum_comm (γ := J) (α := C)]
  simp only [he]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem trace_onC {Φ : J → Channel C D} (h : Operation Φ) (T : Joint A B C) :
    ∑ j, (onC (Φ j) T).trace = T.trace := by
  have he (a : A × B) := h.total (.of fun b b' => T (a,b) (a,b'))
  simp only [trace,diag_apply,of_apply] at he
  simp only [onC,trace,diag_apply,of_apply,Fintype.sum_prod_type (α₁ := A × B)]
  rw [Finset.sum_comm]
  simp only [he]

def born (ψ : Triple A B C) := (ket ψ).trace.re

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem born_nonneg (ψ : Triple A B C) : 0 ≤ born ψ :=
  (Complex.nonneg_iff.mp (ket_ps ψ).trace_nonneg).1

theorem born_reduced (ψ : Triple A B C) : born ψ = (reduced ψ).trace.re := by
  have ht := push_trace (last_complete (A := A × B) (B := C)) (ket ψ)
  rw [← trace_sum,← reduceLast,reduce_pure] at ht
  exact congrArg Complex.re ht.symm

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem born_zero {ψ : Triple A B C} (h : born ψ = 0) : ψ = 0 := by
  have hx := ket_trace ψ
  rw [trace_real (ket_ps ψ),show (ket ψ).trace.re = 0 from h,Complex.ofReal_zero] at hx
  have hz := corr_zero _ hx.symm
  ext i j
  exact congrFun hz (i,j)

theorem normalize_pos {ψ : Triple A B C} (h : 0 < born ψ) :
    ∃ φ : Triple A B C, unitVec φ ∧ ψ = √(born ψ) • φ := by
  refine ⟨√((born ψ)⁻¹) • ψ,?_,?_⟩
  · rw [unitVec,reduce_scale (by positivity),trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
      ← born_reduced,inv_mul_cancel₀ h.ne']
  · rw [Real.sqrt_inv,smul_inv_smul₀ (Real.sqrt_pos_of_pos h).ne']

theorem normalize_branches {X : I → Triple A B C} (ht : ∑ i, born (X i) = 1) :
    ∃ φ : I → Triple A B C, (∀ i, unitVec (φ i)) ∧ ∀ i, X i = √(born (X i)) • φ i := by
  have hh : ∃ i, 0 < born (X i) := by
    by_contra! hn
    have hs := Finset.sum_nonpos (s := Finset.univ) fun i _ => hn i
    linarith
  obtain ⟨k,hk⟩ := hh
  obtain ⟨z,hz,_⟩ := normalize_pos hk
  have he (i) : ∃ v : Triple A B C, unitVec v ∧ X i = √(born (X i)) • v := by
    rcases (born_nonneg (X i)).eq_or_lt with h|h
    · exact ⟨z,hz,by rw [← h,Real.sqrt_zero,zero_smul,born_zero h.symm]⟩
    exact normalize_pos h
  choose φ hφ hr using he
  exact ⟨φ,hφ,hr⟩

end Mregs
end
end LocalMap

section Refine
/-! A refined realization keeps the actual terminal amplitudes and their
coarse classical labels, and reproduces every unnormalized output block. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

variable {X Y Z G : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq G]
  {x : Register} {q : ℕ}

abbrev Blocks (G X Y Z : Type) := G → Joint X Y Z
abbrev Processor (A B C G X Y Z : Type) := Joint A B C →ₗ[ℝ] Blocks G X Y Z

def mark (g : G) (T : Joint X Y Z) : Blocks G X Y Z := fun k => if g=k then T else 0

def labelled (o : Batch X Y Z) (lab : Fin o.n → G) : Blocks G X Y Z :=
  ∑ i, o.w i • mark (lab i) (ket (o.φ i))

def Realized (q : ℕ) (x : Register) (M : Blocks G X Y Z) : Prop :=
  ∃ (o : Batch X Y Z) (lab : Fin o.n → G), Network q x (outputList o) ∧ M = labelled o lab

theorem realize_stop (q : ℕ) (g : G) {ψ : Triple X Y Z} (h : unitVec ψ) :
    Realized q (wire ψ h) (mark g (ket ψ)) := by
  let o : Batch X Y Z := ⟨1,fun _ => 1,fun _ => zero_le_one,by simp,fun _ => ψ,fun _ => h⟩
  refine ⟨o,fun _ => g,.classicalPart q (.stop _ _ ?_),?_⟩
  · intro v; change (∑ _ : Fin 1, (1:ℝ) * v (wire ψ h)) = _; simp
  · simp [labelled,o]

theorem realize_send {y : Register} {M : Blocks G X Y Z} (h : Send x y) (hm : Realized q y M) :
    Realized (q+1) x M := by
  obtain ⟨o,l,hg,he⟩ := hm
  exact ⟨o,l,.send h hg,he⟩

theorem realize_mix {u : I → Register} {w : I → ℝ} {M : I → Blocks G X Y Z}
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (h : LocalMove w x u)
    (ho : ∀ i, Realized q (u i) (M i)) : Realized q x (∑ i, w i • M i) := by
  classical
  choose o lab hl he using ho
  let U := Σ i, Fin (o i).n
  let N := Fintype.card U
  let e : Fin N ≃ U := (Fintype.equivFin U).symm
  let v : U → ℝ := fun a => w a.1 * (o a.1).w a.2
  have hv : ∑ a, v a = 1 := by
    unfold U v
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum,Batch.total,mul_one,ht]
  let b : Batch X Y Z := ⟨N,fun j => v (e j),
    fun j => mul_nonneg (hw _) ((o _).nn _),(e.sum_comp v).trans hv,
    fun j => (o (e j).1).φ (e j).2,fun j => (o _).unit _⟩
  refine ⟨b,fun j => lab (e j).1 (e j).2,.step hw ht h (fun i => outputList (o i)) hl _ ?_,?_⟩
  · intro f
    let r : U → ℝ := fun a => v a * f ((outputList (o a.1)).state a.2)
    apply (e.sum_comp r).trans
    unfold r U
    rw [Fintype.sum_sigma]
    simp only [v,mul_assoc,average,outputList,Finset.mul_sum]
    rfl
  · let r : U → Blocks G X Y Z := fun a => v a • mark (lab a.1 a.2) (ket ((o a.1).φ a.2))
    symm
    apply (e.sum_comp r).trans
    unfold r U
    rw [Fintype.sum_sigma]
    simp only [v,he,labelled,mul_smul,Finset.smul_sum]

theorem realize_fork (x : Register) (q : ℕ) (T : J → Joint A B C) (V : J × I → Triple A B C)
    (hs : (∑ j, (T j).trace).re = 1)
    (hr : ∀ j, T j = ∑ i, ket (V (j,i)))
    (hm : ∀ (φ : J × I → Triple A B C) (h : ∀ i, unitVec (φ i)),
      (∀ i, V i = √(born (V i)) • φ i) →
      LocalMove (fun i => born (V i)) x (fun i => wire (φ i) (h i)))
    (N : J → Processor A B C G X Y Z)
    (hn : ∀ j (ψ : Triple A B C) (h : unitVec ψ), Realized q (wire ψ h) (N j (ket ψ))) :
    Realized q x (∑ j, N j (T j)) := by
  have ht : ∑ i, born (V i) = 1 := by
    simpa only [hr,trace_sum,Complex.re_sum,born,Fintype.sum_prod_type] using hs
  obtain ⟨φ,h,hv⟩ := normalize_branches ht
  have he : ∑ j, N j (T j) = ∑ i : J × I, born (V i) • N i.1 (ket (φ i)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [hr,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_smul,← ket_scale (born_nonneg (V (j,i)))]
    have hu : V (j,i) = ((√(born (V (j,i)))) : ℂ) • φ (j,i) := by
      apply Eq.trans (hv _)
      ext; simp [Complex.real_smul]
    exact congrArg (fun m => N j (ket m)) hu
  rw [he]
  exact realize_mix (fun i => born_nonneg _) ht (hm φ h hv) (fun i => hn i.1 _ (h i))


theorem realizeA {ψ : Triple A B C} (h : unitVec ψ) {Φ : J → Channel A D} (hop : Operation Φ)
    (N : J → Processor D B C G X Y Z)
    (hn : ∀ j (φ : Triple D B C) (g : unitVec φ), Realized q (wire φ g) (N j (ket φ))) :
    Realized q (wire ψ h) (∑ j, N j (onA (Φ j) (ket ψ))) := by
  obtain ⟨K,hK,he⟩ := operation_kraus hop
  refine realize_fork _ q _ (fun i => leftAct (K i) * ψ) ?_ (fun j => liftA ψ (he j)) ?_ N hn
  · rw [trace_onA hop]; exact (whole_state h).tr
  · intro φ g hg
    exact .first _ hK h g hg

theorem realizeB {ψ : Triple A B C} (h : unitVec ψ) {Φ : J → Channel B D} (hop : Operation Φ)
    (N : J → Processor A D C G X Y Z)
    (hn : ∀ j (φ : Triple A D C) (g : unitVec φ), Realized q (wire φ g) (N j (ket φ))) :
    Realized q (wire ψ h) (∑ j, N j (onB (Φ j) (ket ψ))) := by
  obtain ⟨K,hK,he⟩ := operation_kraus hop
  refine realize_fork _ q _ (fun i => rightAct (K i) * ψ) ?_ (fun j => liftB ψ (he j)) ?_ N hn
  · rw [trace_onB hop]; exact (whole_state h).tr
  · intro φ g hg
    exact .second _ hK h g hg

theorem realizeC {ψ : Triple A B C} (h : unitVec ψ) {Φ : J → Channel C D} (hop : Operation Φ)
    (N : J → Processor A B D G X Y Z)
    (hn : ∀ j (φ : Triple A B D) (g : unitVec φ), Realized q (wire φ g) (N j (ket φ))) :
    Realized q (wire ψ h) (∑ j, N j (onC (Φ j) (ket ψ))) := by
  obtain ⟨K,hK,he⟩ := operation_kraus hop
  refine realize_fork _ q _ (fun i => ψ * (conjug (K i))ᴴ) ?_ (fun j => liftC ψ (he j)) ?_ N hn
  · rw [trace_onC hop]; exact (whole_state h).tr
  · intro φ g hg
    exact .third _ (conjug_complete hK) h g hg


omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem weight_ABC (m : Payload A B C) :
    born (atA m) = born (atB m) ∧ born (atB m) = born (atC m) := by
  simp only [born,ket_trace,corr_self,Complex.ofReal_re,len2,vec,atA,atB,atC,of_apply,
    Fintype.sum_prod_type]
  constructor
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem weight_unit {ψ : Triple A B C} : unitVec ψ ↔ born ψ = 1 := by rw [born_reduced]; rfl

end Mregs
end
end Refine

section Circuit
/-! An operational description before refinement. Each node may use a
completely positive instrument with arbitrary classical outcomes and
apply a different continuation after every result. Processors take
unnormalized density operators to the final labelled blocks. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

variable {X Y Z G : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq G]
  {x : Register} {q : ℕ}

inductive Circuit {G X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    [DecidableEq Y] [DecidableEq Z] [DecidableEq G] :
    {A B C : Type} → [Fintype A] → [Fintype B] → [Fintype C] →
    [DecidableEq A] → [DecidableEq B] → [DecidableEq C] →
    ℕ → Processor A B C G X Y Z → Prop where
  | done {q : ℕ} {N : Processor X Y Z G X Y Z} (g : G) (h : ∀ T, N T = mark g T) : Circuit q N
  | applyA {A B C D J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {q : ℕ} {N : Processor A B C G X Y Z} (Φ : J → Channel A D) (h : Operation Φ)
      (L : J → Processor D B C G X Y Z) (sub : ∀ j, Circuit q (L j))
      (he : ∀ T, N T = ∑ j, L j (onA (Φ j) T)) : Circuit q N
  | applyB {A B C D J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {q : ℕ} {N : Processor A B C G X Y Z} (Φ : J → Channel B D) (h : Operation Φ)
      (L : J → Processor A D C G X Y Z) (sub : ∀ j, Circuit q (L j))
      (he : ∀ T, N T = ∑ j, L j (onB (Φ j) T)) : Circuit q N
  | applyC {A B C D J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {q : ℕ} {N : Processor A B C G X Y Z} (Φ : J → Channel C D) (h : Operation Φ)
      (L : J → Processor A B D G X Y Z) (sub : ∀ j, Circuit q (L j))
      (he : ∀ T, N T = ∑ j, L j (onC (Φ j) T)) : Circuit q N
  | routeAB {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      {q : ℕ} {N : Processor (A × Bool) B C G X Y Z}
      (L : Processor A (B × Bool) C G X Y Z) (sub : Circuit q L)
      (he : ∀ m : Payload A B C, N (ket (atA m)) = L (ket (atB m))) : Circuit (q+1) N
  | routeBA {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      {q : ℕ} {N : Processor A (B × Bool) C G X Y Z}
      (L : Processor (A × Bool) B C G X Y Z) (sub : Circuit q L)
      (he : ∀ m : Payload A B C, N (ket (atB m)) = L (ket (atA m))) : Circuit (q+1) N
  | routeAC {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      {q : ℕ} {N : Processor (A × Bool) B C G X Y Z}
      (L : Processor A B (C × Bool) G X Y Z) (sub : Circuit q L)
      (he : ∀ m : Payload A B C, N (ket (atA m)) = L (ket (atC m))) : Circuit (q+1) N
  | routeCA {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      {q : ℕ} {N : Processor A B (C × Bool) G X Y Z}
      (L : Processor (A × Bool) B C G X Y Z) (sub : Circuit q L)
      (he : ∀ m : Payload A B C, N (ket (atC m)) = L (ket (atA m))) : Circuit (q+1) N
  | routeBC {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      {q : ℕ} {N : Processor A (B × Bool) C G X Y Z}
      (L : Processor A B (C × Bool) G X Y Z) (sub : Circuit q L)
      (he : ∀ m : Payload A B C, N (ket (atB m)) = L (ket (atC m))) : Circuit (q+1) N
  | routeCB {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      {q : ℕ} {N : Processor A B (C × Bool) G X Y Z}
      (L : Processor A (B × Bool) C G X Y Z) (sub : Circuit q L)
      (he : ∀ m : Payload A B C, N (ket (atC m)) = L (ket (atB m))) : Circuit (q+1) N

theorem refine_circuit {N : Processor A B C G X Y Z} (hc : Circuit q N) :
    ∀ (ψ : Triple A B C) (h : unitVec ψ), Realized q (wire ψ h) (N (ket ψ)) := by
  induction hc with
  | done g he =>
    intro ψ h
    rw [he]
    exact realize_stop _ _ h
  | applyA Φ hΦ L _ he ih =>
    intro ψ h
    rw [he]
    exact realizeA h hΦ L ih
  | applyB Φ hΦ L _ he ih =>
    intro ψ h
    rw [he]
    exact realizeB h hΦ L ih
  | applyC Φ hΦ L _ he ih =>
    intro ψ h
    rw [he]
    exact realizeC h hΦ L ih
  | routeAB L _ he ih =>
    intro ψ h
    let m := fun a b c t => ψ ((a,t),b) c
    have hs : unitVec (atA m) := h
    obtain ⟨h₁,h₂⟩ := weight_ABC m
    have ht : unitVec (atB m) := weight_unit.mpr (h₁.symm.trans (weight_unit.mp hs))
    exact (he m).symm ▸ realize_send (.fromAtoB m hs ht) (ih _ ht)
  | routeBA L _ he ih =>
    intro ψ h
    let m := fun a b c t => ψ (a,(b,t)) c
    have hs : unitVec (atB m) := h
    obtain ⟨h₁,h₂⟩ := weight_ABC m
    have ht : unitVec (atA m) := weight_unit.mpr (h₁.symm.symm.trans (weight_unit.mp hs))
    exact (he m).symm ▸ realize_send (.fromBtoA m hs ht) (ih _ ht)
  | routeAC L _ he ih =>
    intro ψ h
    let m := fun a b c t => ψ ((a,t),b) c
    have hs : unitVec (atA m) := h
    obtain ⟨h₁,h₂⟩ := weight_ABC m
    have ht : unitVec (atC m) := weight_unit.mpr ((h₁.trans h₂).symm.trans (weight_unit.mp hs))
    exact (he m).symm ▸ realize_send (.fromAtoC m hs ht) (ih _ ht)
  | routeCA L _ he ih =>
    intro ψ h
    let m := fun a b c t => ψ (a,b) (c,t)
    have hs : unitVec (atC m) := h
    obtain ⟨h₁,h₂⟩ := weight_ABC m
    have ht : unitVec (atA m) := weight_unit.mpr ((h₂.symm.trans h₁.symm).symm.trans (weight_unit.mp hs))
    exact (he m).symm ▸ realize_send (.fromCtoA m hs ht) (ih _ ht)
  | routeBC L _ he ih =>
    intro ψ h
    let m := fun a b c t => ψ (a,(b,t)) c
    have hs : unitVec (atB m) := h
    obtain ⟨h₁,h₂⟩ := weight_ABC m
    have ht : unitVec (atC m) := weight_unit.mpr (h₂.symm.trans (weight_unit.mp hs))
    exact (he m).symm ▸ realize_send (.fromBtoC m hs ht) (ih _ ht)
  | routeCB L _ he ih =>
    intro ψ h
    let m := fun a b c t => ψ (a,b) (c,t)
    have hs : unitVec (atC m) := h
    obtain ⟨h₁,h₂⟩ := weight_ABC m
    have ht : unitVec (atB m) := weight_unit.mpr (h₂.symm.symm.trans (weight_unit.mp hs))
    exact (he m).symm ▸ realize_send (.fromCtoB m hs ht) (ih _ ht)

end Mregs
end
end Circuit

section ChannelCount
/-! The convergent gross-rate special case of (2). A finite-block
output is in the trace closure of circuits on the specified registers. -/
noncomputable section
open Matrix Real Set Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

theorem circuit_output {q : ℕ} {s t : Input} {N : Processor s.A s.B s.C Unit t.A t.B t.C}
    (h : Circuit q N) :
    ∃ o : Batch t.A t.B t.C, Network q (reg s) (outputList o) ∧
      N (ket s.ψ) () = forget o := by
  obtain ⟨o,lab,ho,he⟩ := refine_circuit h s.ψ s.unit
  refine ⟨o,ho,?_⟩
  rw [he]
  simp [labelled,mark,forget,Finset.sum_apply]

/-- No branch decomposition is imposed on the mixed output. -/
def ChannelLimit (q : ℕ) (x : Register) (t : Input) (Ω : Joint t.A t.B t.C) : Prop :=
  State Ω ∧ ∀ η : ℝ, 0 < η →
    ∃ (s : Input) (_ : reg s = x) (N : Processor s.A s.B s.C Unit t.A t.B t.C),
      Circuit q N ∧ halfTrace (Ω - N (ket s.ψ) ()) ≤ η

theorem limit_refinement {q : ℕ} {x : Register} {t : Input} {Ω : Joint t.A t.B t.C}
    (h : ChannelLimit q x t Ω) : Reachable q x t Ω := by
  refine ⟨h.1,fun η hη => ?_⟩
  obtain ⟨s,rfl,N,hn,he⟩ := h.2 η hη
  obtain ⟨o,ho,hh⟩ := circuit_output (s := s) (t := t) hn
  exact ⟨o,ho,hh ▸ he⟩

def ChannelArrow (n : ℕ → ℕ) (src dst : ℕ → Register) : Prop :=
  ∃ (q : ℕ → ℕ) (t : ℕ → Input) (Ω : ∀ j, Joint (t j).A (t j).B (t j).C),
    Tendsto (fun j => (q j : ℝ) / n j) atTop (𝓝 0) ∧
    (∀ j, reg (t j) = dst j ∧ ChannelLimit (q j) (src j) (t j) (Ω j)) ∧
    Tendsto (fun j => halfTrace (ket (t j).ψ - Ω j)) atTop (𝓝 0)

theorem channel_arrow {n : ℕ → ℕ} {src dst : ℕ → Register} (h : ChannelArrow n src dst) :
    PhysicalArrow n src dst := by
  obtain ⟨q,t,Ω,hq,ht,he⟩ := h
  exact ⟨q,_,hq,he,fun j => ⟨t j,(ht j).1,Ω j,limit_refinement (ht j).2,le_rfl⟩⟩

variable {k : ℕ}

/-- Independent block sizes and separate integer counts with common
nonnegative two-sided finite rates. -/
def TwoSided (g : Fin k → Register) (ψ : Register) (x y : Fin k → ℝ) : Prop :=
  (0 ≤ x ∧ 0 ≤ y) ∧
  (∃ (n : ℕ → ℕ) (a b : ℕ → Fin k → ℕ),
    Tendsto n atTop atTop ∧ Rates n a x ∧ Rates n b y ∧
    ChannelArrow n (fun j => n j • ψ + bundle g (b j)) (fun j => bundle g (a j))) ∧
  (∃ (m : ℕ → ℕ) (a b : ℕ → Fin k → ℕ),
    Tendsto m atTop atTop ∧ Rates m a x ∧ Rates m b y ∧
    ChannelArrow m (fun j => bundle g (a j)) (fun j => m j • ψ + bundle g (b j)))

def Admits (g : Fin k → Register) (d : Overlap) := ∃ x y, TwoSided g (family d) x y

theorem two_sided_refinement {g : Fin k → Register} {ψ : Register} {x y : Fin k → ℝ}
    (h : TwoSided g ψ x y) : Reversible g ψ x y := by
  obtain ⟨hn,⟨n,a,b,hl,ha,hb,hf⟩,⟨m,c,d,hm,hc,hd,hr⟩⟩ := h
  exact ⟨hn,⟨n,a,b,hl,ha,hb,channel_arrow hf⟩,⟨m,c,d,hm,hc,hd,channel_arrow hr⟩⟩

/-- Analogue of (20) in the gross-rate special case. -/
theorem equation20 {g : Fin k → Register} {ψ : Register} {x y : Fin k → ℝ}
    (h : TwoSided g ψ x y) (p : Parameter) :
    measureE p ψ = ∑ i, (x i - y i) * measureE p (g i) :=
  physical_balance (two_sided_refinement h) p

/-- Gross-rate case of Theorem A, including the k+1 explicit test states. -/
theorem theoremA_channels (g : Fin k → Register) :
    Finite {d // Admits g d} ∧ Nat.card {d // Admits g d} ≤ k ∧
      ∃ i : Fin (k+1), ¬ Admits g (testPoint i) := by
  have hr (d) : Admits g d → GeneratesFamily g d := by
    rintro ⟨x,y,h⟩
    exact ⟨x,y,two_sided_refinement h⟩
  obtain ⟨hf,hc⟩ := theoremA g
  let ι : {d // Admits g d} → {d // GeneratesFamily g d} := fun d => ⟨d.val,hr d.val d.property⟩
  have hi : Function.Injective ι := fun _ _ he =>
    Subtype.ext (congrArg (fun z : {d // GeneratesFamily g d} => z.val) he)
  obtain ⟨i,hh⟩ := theoremA_test g
  exact ⟨Finite.of_injective ι hi,(Nat.card_le_card_of_injective ι hi).trans hc,
    i,fun h => hh (hr _ h)⟩

theorem no_finite_list (g : Fin k → Register) :
    ¬ ∀ ψ : Vectors Bool Bool Bool, ∃ x y, TwoSided g (wire ψ.val ψ.property) x y := by
  intro h
  obtain ⟨i,hi⟩ := (theoremA_channels g).2.2
  exact hi (h ⟨records (testPoint i),records_unit (testPoint i).property⟩)

end Mregs
end
end ChannelCount

section Identity
/-! Non-vacuity and sharpness. An identity channel exactly realizes a
matching product. A listed state is available at unit rate. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem half_zero (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    halfTrace (0 : Op A B) = 0 := by
  have hz := isHermitian_zero (n := A × B) (α := ℂ)
  rw [halfTrace,dite_eq_left hz]
  have hs : spect hz.eigenvectorUnitary hz.eigenvalues = 0 := by
    rw [spect_eq]; exact hz.spectral_theorem.symm
  have hv (i) : hz.eigenvalues i = 0 := by
    rw [← spect_probs hz.eigenvectorUnitary hz.eigenvalues i,hs]
    simp [expect]
  simp only [hv,abs_zero,Finset.sum_const_zero,zero_div]

theorem idle (x : Input) : ChannelLimit 0 (reg x) x (ket x.ψ) := by
  let N : Processor x.A x.B x.C Unit x.A x.B x.C :=
    {toFun := fun T _ => T, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  refine ⟨whole_state x.unit,fun η hη => ⟨x,rfl,N,.done () ?_,?_⟩⟩
  · intro T
    funext j
    simp [N,mark]
  · change halfTrace (ket x.ψ - ket x.ψ) ≤ η
    rw [sub_self,half_zero]
    exact hη.le

open Filter Topology in
theorem identity_arrow (n : ℕ → ℕ) {x y : ℕ → Register} (h : ∀ i, x i = y i) :
    ChannelArrow n x y := by
  choose t ht using fun i => (Quotient.exists_rep (x i) : ∃ z : Input, reg z = x i)
  refine ⟨fun _ => 0,t,fun i => ket (t i).ψ,?_,?_,?_⟩
  · simp
  · exact fun i => ⟨(ht i).trans (h i),ht i ▸ idle (t i)⟩
  · simp only [sub_self,half_zero]; exact tendsto_const_nhds

open Filter Topology in
theorem listed {k : ℕ} (g : Fin k → Register) (i : Fin k) :
    ∃ x y, TwoSided g (g i) x y := by
  let x : Fin k → ℝ := fun l => if l = i then 1 else 0
  let a : ℕ → Fin k → ℕ := fun n l => if l = i then n else 0
  have ha : Rates id a x := by
    intro l
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [a,x,ite_div,div_self (show (n:ℝ) ≠ 0 by positivity)]
  have hb : Rates (k := k) id 0 0 := by
    intro l
    simp only [Pi.zero_apply,Nat.cast_zero,zero_div]; exact tendsto_const_nhds
  have he (n : ℕ) : id n • g i + bundle g 0 = bundle g (a n) := by
    simp [bundle,a,ite_smul]
  exact ⟨x,0,⟨fun j => by change 0 ≤ x j; unfold x; split <;> norm_num,le_rfl⟩,
    ⟨id,a,0,tendsto_id,ha,hb,identity_arrow _ he⟩,
    ⟨id,a,0,tendsto_id,ha,hb,identity_arrow _ (fun n => (he n).symm)⟩⟩

end Mregs
end
end Identity

section Coarse
/-! Coarse-grained pure outcomes of limiting instruments. Compare their
expectations with those of a refinement, allowing the terminal probabilities
and conditional states both to vary. -/
noncomputable section
open Matrix Real Set Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C G : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype G] [DecidableEq G]

theorem small_effect {T : Op A B} (hd : T.IsHermitian) {ρ : Obs A B} (hn : Normal ρ) :
    |ρ T| ≤ (1+1) * halfTrace T := by
  let U := hd.eigenvectorUnitary
  let r := hd.eigenvalues
  have he : T = spect U r := by rw [spect_eq]; exact hd.spectral_theorem
  have hi (i) : |r i * ρ (proj U i)| ≤ |r i| := by
    rw [abs_mul,abs_of_nonneg (hn.pos _ (proj_psd _ _))]
    exact mul_le_of_le_one_right (abs_nonneg _) ((expect_bound hn (proj_psd U i)).trans
      (proj_trace U i).le)
  rw [halfTrace,dite_eq_left hd,mul_div_cancel₀ _ (by norm_num : (1:ℝ)+1 ≠ 0),
    show ρ T = ρ (spect U r) from congrArg ρ he,spect,map_sum]
  simp only [map_smul,smul_eq_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hi i)

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype G] in
theorem labelled_ps (o : Batch A B C) (lab : Fin o.n → G) (j : G) :
    (labelled o lab j).PosSemidef := by
  rw [labelled,Finset.sum_apply]
  apply posSemidef_sum
  intro i _
  rw [Pi.smul_apply]
  apply PosSemidef.smul _ (o.nn i)
  unfold mark
  split
  · exact ket_ps _
  exact .zero

def hit (u : G → Vectors A B C) (o : Batch A B C) (lab : Fin o.n → G) (j : G) :=
  expect (ket (u j).val) (labelled o lab j)

theorem hit_sum (u : G → Vectors A B C) (o : Batch A B C) (lab : Fin o.n → G) (f : G → ℝ) :
    ∑ j, hit u o lab j * f j =
      ∑ i, o.w i * ((1 - pureDist (o.φ i) (u (lab i)).val ^ 2) * f (lab i)) := by
  have hh (i j) : expect (ket (u j).val) (mark (lab i) (ket (o.φ i)) j) =
      if lab i = j then 1 - pureDist (o.φ i) (u j).val ^ 2 else 0 := by
    unfold mark
    split
    · rw [(pure_distance_split (whole_state (o.unit i)) (whole_state (u j).property)).1,
        sub_sub_cancel,← (ket_overlap _ _).1,trace_mul_comm]
      rfl
    · exact map_zero _
  simp only [hit,labelled,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,smul_eq_mul,hh,
    Finset.sum_mul,mul_ite,mul_zero,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_assoc]

theorem loss_sum (u : G → Vectors A B C) (o : Batch A B C) (lab : Fin o.n → G) :
    ∑ i, o.w i * pureDist (o.φ i) (u (lab i)).val ^ 2 = 1 - ∑ j, hit u o lab j := by
  have hh := hit_sum u o lab (fun _ => 1)
  simp only [mul_one,mul_sub,Finset.sum_sub_distrib,o.total] at hh
  rw [hh,sub_sub_cancel]

omit [Fintype G] in
theorem hit_error (u : G → Vectors A B C) (o : Batch A B C) (lab : Fin o.n → G)
    (j : G) {w : ℝ} (hw : 0 ≤ w) :
    |w - hit u o lab j| ≤ (1+1) * halfTrace (w • ket (u j).val - labelled o lab j) := by
  have hh := small_effect (((ket_ps (u j).val).smul hw).isHermitian.sub
    (labelled_ps o lab j).isHermitian) (state_normal (whole_state (u j).property))
  rw [map_sub,map_smul,smul_eq_mul,pure_survival (u j).property,mul_one] at hh
  exact hh


omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem test_cost {f : Vectors A B C → ℝ} (hf : testable f) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, ∀ ψ φ : Vectors A B C,
      |f ψ - (1 - pureDist ψ.val φ.val ^ 2) * f φ| ≤ ε + K * pureDist ψ.val φ.val ^ 2 := by
  obtain ⟨⟨M,hM⟩,hc⟩ := hf
  obtain ⟨d,hd,hc⟩ := hc ε he
  refine ⟨M + (M+M) / d^2,fun ψ φ => ?_⟩
  let t := pureDist ψ.val φ.val
  have h0 := (abs_nonneg _).trans (hM ψ)
  have hh : |f ψ - f φ| ≤ ε + (M+M) / d^2 * t^2 := by
    rcases lt_or_ge t d with h|h
    · exact (hc ψ φ h).trans (le_add_of_nonneg_right (by positivity))
    · apply (abs_sub _ _).trans
      apply (add_le_add (hM _) (hM _)).trans
      apply le_add_of_nonneg_of_le he.le
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  change |f ψ - (1 - t^2)*f φ| ≤ ε + _ * t^2
  rw [sub_mul,one_mul,← sub_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
  linarith only [hh,mul_le_mul_of_nonneg_left (hM φ) (sq_nonneg t)]

theorem test_bound {f : Vectors A B C → ℝ} {ε K : ℝ}
    (h : ∀ ψ φ : Vectors A B C,
      |f ψ - (1 - pureDist ψ.val φ.val ^ 2) * f φ| ≤ ε + K * pureDist ψ.val φ.val ^ 2)
    (u : G → Vectors A B C) (o : Batch A B C) (lab : Fin o.n → G) :
    |batchEval o f - ∑ j, hit u o lab j * f (u j)| ≤ ε + K * (1 - ∑ j, hit u o lab j) := by
  rw [hit_sum u o lab (fun j => f (u j)),batchEval,← Finset.sum_sub_distrib,← loss_sum u o lab]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h ⟨o.φ i,o.unit i⟩ (u (lab i))) (o.nn i)
  simp only [← mul_sub,abs_mul,abs_of_nonneg (o.nn _)]
  apply hh.trans
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,o.total,one_mul,Finset.mul_sum]
  apply le_of_eq
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tests_converge {f : Vectors A B C → ℝ} (hf : testable f) {u : G → Vectors A B C}
    {o : ℕ → Batch A B C} {lab : ∀ n, Fin (o n).n → G} {w : G → ℝ} (h1 : ∑ j, w j = 1)
    (hh : ∀ j, Tendsto (fun n => hit u (o n) (lab n) j) atTop (𝓝 (w j))) :
    Tendsto (fun n => batchEval (o n) f) atTop (𝓝 (∑ j, w j * f (u j))) := by
  have hv := tendsto_finsetSum Finset.univ fun j _ => (hh j).mul_const (f (u j))
  have hz := tendsto_finsetSum Finset.univ fun j _ => hh j
  rw [h1] at hz
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨K,hK⟩ := test_cost hf (show 0 < ε/3 by positivity)
  have hb := ((((tendsto_const_nhds (x := (1:ℝ))).sub hz).const_mul K).const_add (ε/3))
  rw [sub_self,mul_zero,add_zero] at hb
  have hsmall := hb.eventually (gt_mem_nhds (show ε/3 < ε/2 by linarith))
  have hnear := (Metric.tendsto_nhds.mp hv) (ε/2) (by positivity)
  filter_upwards [hsmall,hnear] with n hn hr
  have ha := (test_bound hK u (o n) (lab n)).trans_lt hn
  rw [Real.dist_eq] at hr ⊢
  apply lt_of_le_of_lt (abs_sub_le _ _ _)
  exact (add_lt_add ha hr).trans_eq (add_halves _)


theorem zero_network {x : Register} {o : Ensemble Register} (h : Network 0 x o) : FiniteLOCC x o := by
  generalize he : 0 = q at h
  induction h with
  | classicalPart _ h => exact h
  | send => simp at he
  | step hw ht hm l _ o hh ih => exact .step hw ht hm l (fun j => ih j he) o hh

/-- Trace closure of finite CP instrument trees with a fixed list of
classical output labels. The ideal block at j has trace t.w j. -/
def InstrumentLimit (x : Register) (t : Batch A B C) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (s : Input) (_ : reg s = x) (N : Processor s.A s.B s.C (Fin t.n) A B C),
    Circuit 0 N ∧ ∀ j, halfTrace (t.w j • ket (t.φ j) - N (ket s.ψ) j) ≤ η

theorem instrument_law {x : Register} {t : Batch A B C} (h : InstrumentLimit x t) :
    PureLOCC x (batchEval t) := by
  let u (j : Fin t.n) : Vectors A B C := ⟨t.φ j,t.unit j⟩
  have hb (n : ℕ) : ∃ (o : Batch A B C) (lab : Fin o.n → Fin t.n),
      FiniteLOCC x (outputList o) ∧
      ∀ j, |t.w j - hit u o lab j| ≤ (1+1) * (1 / (n+1 : ℝ)) := by
    obtain ⟨s,rfl,N,hn,he⟩ := h _ (by positivity : (0:ℝ) < 1 / (n+1 : ℝ))
    obtain ⟨o,l,ho,hm⟩ := refine_circuit hn s.ψ s.unit
    refine ⟨o,l,zero_network ho,fun j => ?_⟩
    rw [hm] at he
    exact (hit_error u o l j (t.nn j)).trans (mul_le_mul_of_nonneg_left (he j) (by norm_num))
  choose o lab hg he using hb
  have hh (j) : Tendsto (fun n => hit u (o n) (lab n) j) atTop (𝓝 (t.w j)) := by
    have hz := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1+1)
    rw [mul_zero] at hz
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq,abs_sub_comm]
    exact (he n j).trans_lt hn
  intro s hs ε hε
  have hev : ∀ᶠ n in atTop, ∀ f ∈ s, |batchEval t f - batchEval (o n) f| < ε := by
    apply (eventually_all_finset s).mpr
    intro f hf
    have hl : Tendsto (fun n => batchEval (o n) f) atTop (𝓝 (batchEval t f)) :=
      tests_converge (hs f hf) t.total hh
    filter_upwards [Metric.tendsto_nhds.mp hl ε hε] with n hn
    rw [abs_sub_comm,← Real.dist_eq]; exact hn
  obtain ⟨n,hn⟩ := hev.exists
  exact ⟨o n,hg n,hn⟩

theorem labelled_average (p : Parameter) {x : Register} {t : Batch A B C} (h : InstrumentLimit x t) :
    ∑ j, t.w j * measureE p (wire (t.φ j) (t.unit j)) ≤ measureE p x :=
  average_limit p (instrument_law h)

end Mregs
end
end Coarse

section TraceNorm
/-! Relating the pure-overlap expression to the half trace norm, and
restating the continuity bounds using all three local dimensions. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem half_from_cubic {T : Op A B} (hd : T.IsHermitian) {t : ℝ} (ht : 0 < t)
    (h2 : (T*T).trace.re = t^2+t^2) (h3 : T*T*T = t^2 • T) : halfTrace T = t := by
  let U := hd.eigenvectorUnitary
  let r := hd.eigenvalues
  have he : T = spect U r := by rw [spect_eq]; exact hd.spectral_theorem
  have hs : ∑ i, r i * r i = t^2+t^2 := by
    rw [← spect_trace U,← spect_mul,← he,h2]
  have hh : spect U (fun i => r i * r i * r i) = t^2 • spect U r := by
    rw [← spect_mul,← spect_mul,← he,h3]
  have hi (i) : |r i| * t = r i * r i := by
    have hx := spect_probs U (fun i => r i * r i * r i) i
    rw [hh,expect_scale,LinearMap.smul_apply,smul_eq_mul,spect_probs] at hx
    by_cases hz : r i = 0
    · simp [hz]
    have ht' := mul_right_cancel₀ hz hx
    have ha : |r i| = t := by
      have hb : |r i|^2 = t^2 := by rw [sq_abs, sq (r i),← ht']
      nlinarith [abs_nonneg (r i)]
    rw [ha,← ht',sq]
  rw [halfTrace,dite_eq_left hd,div_eq_iff (by norm_num : (1:ℝ)+1 ≠ 0)]
  apply mul_right_cancel₀ ht.ne'
  change (∑ i, |r i|) * t = _
  rw [Finset.sum_mul]
  simp only [hi,hs]
  ring

theorem pure_half {ψ φ : Triple A B C} (h : unitVec ψ) (g : unitVec φ) :
    halfTrace (ket ψ - ket φ) = pureDist ψ φ := by
  rcases (show 0 ≤ pureDist ψ φ from Real.sqrt_nonneg _).eq_or_lt with hz|ht
  · obtain ⟨_,u,v,_,_,hh⟩ := pure_distance_split (whole_state h) (whole_state g)
    rw [← hz,zero_smul] at hh
    rw [hh,half_zero,hz]
  obtain ⟨_,h2,h3⟩ := pure_moments (whole_state h) (whole_state g)
  exact half_from_cubic ((ket_ps ψ).isHermitian.sub (ket_ps φ).isHermitian) ht h2 h3

def binary (x : ℝ) := -(x*bits x + (1-x)*bits (1-x))

theorem penalty_formula {t : ℝ} (ht : 0 ≤ t) (k : ℝ) :
    penalty k t = t*k + (1+t)*binary (t/(1+t)) := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [penalty,binary,bits]
  have hd : 0 < 1+t := by positivity
  rw [penalty,binary,show 1-t/(1+t)=1/(1+t) by field_simp; ring]
  have he : bits (t/(1+t)) = bits t - bits (1+t) := by
    rw [bits,bits,bits,Real.log_div ht.ne' hd.ne',sub_div]
  rw [he,one_div,show bits (1+t)⁻¹ = -bits (1+t) by rw [bits,bits,Real.log_inv,neg_div]]
  field_simp
  ring

omit [DecidableEq A] [DecidableEq B] in
theorem full_size {ψ : Triple A B C} (h : unitVec ψ) :
    bits (Fintype.card (A × B)) ≤ bits (Fintype.card ((A × B) × C)) := by
  classical
  have ht := size_pos (whole_state h)
  have ha := size_pos (pure_state h)
  have h0 : 0 < Fintype.card ((A × B) × C) := by exact_mod_cast ht
  rw [Fintype.card_prod] at h0
  have hc := Nat.pos_of_mul_pos_left h0
  unfold bits
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply Real.log_le_log ha
  rw [Fintype.card_prod (A × B) C]
  exact_mod_cast Nat.le_mul_of_pos_right _ hc

def fullBits (A B C : Type) [Fintype A] [Fintype B] [Fintype C] :=
  bits (Fintype.card ((A × B) × C))

theorem continuity_printed (p : Parameter) (ψ φ : Vectors A B C) :
    |readE p ψ - readE p φ| ≤
      2 * penalty (fullBits A B C) (halfTrace (ket ψ.val - ket φ.val)) := by
  have hh := measure_modulus p ψ.property φ.property
  rw [pure_half ψ.property φ.property]
  have ht : 0 ≤ pureDist ψ.val φ.val := Real.sqrt_nonneg _
  have hu : penalty (bits (Fintype.card (A × B))) (pureDist ψ.val φ.val) ≤
      penalty (fullBits A B C) (pureDist ψ.val φ.val) :=
    add_le_add (mul_le_mul_of_nonneg_left (full_size ψ.property) ht) le_rfl
  apply (hh.trans hu).trans
  linarith only [((abs_nonneg _).trans hh).trans hu]

theorem uniform_printed (p : Parameter) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] (ψ φ : Vectors A B C),
      halfTrace (ket ψ.val - ket φ.val) < δ →
      |readE p ψ - readE p φ| ≤ ε * (1 + fullBits A B C) := by
  obtain ⟨δ,hd,h⟩ := uniform_E p he
  refine ⟨δ,hd,?_⟩
  intro A B C _ _ _ _ _ _ ψ φ ht
  rw [pure_half ψ.property φ.property] at ht
  exact (h ψ φ ht).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (full_size ψ.property)) he.le)

end Mregs
end
end TraceNorm

section Budget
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
end
end Budget

section Net
/-! Signed rates, v2.0.0, (2), p. 2. Gross limits will be selected separately
on the two legs and eliminated before the inequalities are combined. -/
noncomputable section
open Filter Topology Set
namespace Mregs

variable {k : ℕ}

def GrossBound (n : ℕ → ℕ) (a : ℕ → Fin k → ℕ) : Prop :=
  ∀ i, BddAbove (range (fun j => (a j i : ℝ) / n j))

def NetLeg (n : ℕ → ℕ) (a b : ℕ → Fin k → ℕ) (z : Fin k → ℝ) : Prop :=
  Tendsto n atTop atTop ∧ GrossBound n a ∧ GrossBound n b ∧
  ∀ i, Tendsto (fun j => ((a j i : ℝ) - b j i) / n j) atTop (𝓝 (z i))

def NetTwoSided (g : Fin k → Register) (ψ : Register) (z : Fin k → ℝ) : Prop :=
  (∃ n a b, NetLeg n a b z ∧
    ChannelArrow n (fun j => n j • ψ + bundle g (b j)) (fun j => bundle g (a j))) ∧
  (∃ m a b, NetLeg m a b z ∧
    ChannelArrow m (fun j => bundle g (a j)) (fun j => m j • ψ + bundle g (b j)))

theorem rates_net {n : ℕ → ℕ} {a b : ℕ → Fin k → ℕ} {x y : Fin k → ℝ}
    (hn : Tendsto n atTop atTop) (ha : Rates n a x) (hb : Rates n b y) :
    NetLeg n a b (x-y) := by
  refine ⟨hn,fun i => (ha i).bddAbove_range,fun i => (hb i).bddAbove_range,fun i => ?_⟩
  simpa only [Pi.sub_apply, sub_div] using (ha i).sub (hb i)

theorem twoSided_net {g : Fin k → Register} {ψ : Register} {x y : Fin k → ℝ}
    (h : TwoSided g ψ x y) : NetTwoSided g ψ (x-y) := by
  obtain ⟨_,⟨n,a,b,hn,ha,hb,hf⟩,⟨m,c,d,hm,hc,hd,hr⟩⟩ := h
  exact ⟨⟨n,a,b,rates_net hn ha hb,hf⟩,⟨m,c,d,rates_net hm hc hd,hr⟩⟩

theorem gross_subsequence {n : ℕ → ℕ} {a b : ℕ → Fin k → ℕ} {z : Fin k → ℝ}
    (h : NetLeg n a b z) :
    ∃ (r : ℕ → ℕ) (y : Fin k → ℝ), Tendsto r atTop atTop ∧
      Rates (n ∘ r) (a ∘ r) (z+y) ∧ Rates (n ∘ r) (b ∘ r) y := by
  obtain ⟨_,_,hb,hz⟩ := h
  choose c hc using hb
  let u (j : ℕ) (i : Fin k) := (b j i : ℝ) / n j
  have hu : ∀ᶠ j in atTop, u j ∈ Icc 0 c :=
    Eventually.of_forall fun j =>
      ⟨fun i => show (0 : ℝ) ≤ (b j i : ℝ) / n j by positivity,
       fun i => hc i (mem_range_self j)⟩
  obtain ⟨y,_,r,hr,hy⟩ := isCompact_Icc.tendsto_subseq' hu.frequently
  have ht := hr.tendsto_atTop
  have hby : Rates (n ∘ r) (b ∘ r) y := tendsto_pi_nhds.mp hy
  refine ⟨r,y,ht,fun i => ?_,hby⟩
  apply (((hz i).comp ht).add (hby i)).congr
  intro j
  simp only [Function.comp_apply,sub_div,sub_add_cancel]

theorem restrict_arrow {n r : ℕ → ℕ} {src dst : ℕ → Register}
    (h : ChannelArrow n src dst) (hr : Tendsto r atTop atTop) :
    Arrow assisted (n ∘ r) (src ∘ r) (dst ∘ r) := by
  obtain ⟨q,e,hq,he,hf⟩ := channel_arrow h
  exact arrow_bridge ⟨q ∘ r,e ∘ r,hq.comp hr,he.comp hr,fun j => hf (r j)⟩

/-- Analogue of (20) using the global measures for every target. -/
theorem equation20_net {g : Fin k → Register} {ψ : Register} {z : Fin k → ℝ}
    (h : NetTwoSided g ψ z) (p : Parameter) :
    measureE p ψ = ∑ i, z i * measureE p (g i) := by
  obtain ⟨⟨n,a,b,hn,hf⟩,⟨m,c,d,hm,hr⟩⟩ := h
  obtain ⟨r,y,ht,ha,hb⟩ := gross_subsequence hn
  obtain ⟨s,w,hu,hc,hd⟩ := gross_subsequence hm
  have f := arrow_limit (good_E p) (hn.1.comp ht) (restrict_arrow hf ht)
    (combined_limit (hn.1.comp ht) hb (measureE p) g ψ)
    (bundle_limit ha (measureE p) g) (bundle_limit ha assisted.size g)
  have v := arrow_limit (good_E p) (hm.1.comp hu) (restrict_arrow hr hu)
    (bundle_limit hc (measureE p) g) (combined_limit (hm.1.comp hu) hd (measureE p) g ψ)
    (combined_limit (hm.1.comp hu) hd assisted.size g ψ)
  simp only [value,Pi.add_apply,add_mul,Finset.sum_add_distrib,Function.comp_apply] at f v
  exact le_antisymm (le_of_add_le_add_right v) (le_of_add_le_add_right f)

theorem profile_balance {g : Fin k → Register} {d : Overlap} {z : Fin k → ℝ}
    (h : NetTwoSided g (family d) z) (p : Parameter) :
    values d p = ∑ i, z i * measureE p (g i) :=
  (measure_family d p).symm.trans (equation20_net h p)

theorem listed_net (g : Fin k → Register) (i : Fin k) :
    ∃ z, NetTwoSided g (g i) z := by
  obtain ⟨x,y,h⟩ := listed g i
  exact ⟨x-y,twoSided_net h⟩

end Mregs
end
end Net

section Repertoire
/-! Finite lists and arbitrary repertoires. A target may choose its own
list but every count on both legs must refer to that one list. -/
noncomputable section
open Filter Topology Set
namespace Mregs

variable {k : ℕ}

/-- Ordinary generation in Section 1.2 has identically zero borrowing. -/
def Ordinary (g : Fin k → Register) (ψ : Register) : Prop :=
  ∃ z : Fin k → ℝ,
    (∃ n a, NetLeg n a 0 z ∧
      ChannelArrow n (fun j => n j • ψ) (fun j => bundle g (a j))) ∧
    (∃ m a, NetLeg m a 0 z ∧
      ChannelArrow m (fun j => bundle g (a j)) (fun j => m j • ψ))

theorem ordinary_net {g : Fin k → Register} {ψ : Register}
    (h : Ordinary g ψ) : ∃ z, NetTwoSided g ψ z := by
  obtain ⟨z,⟨n,a,hn,hf⟩,⟨m,c,hm,hr⟩⟩ := h
  refine ⟨z,⟨n,a,0,hn,?_⟩,⟨m,c,0,hm,?_⟩⟩
  · simpa [bundle] using hf
  · simpa [bundle] using hr

def FromSet (S : Set Register) (ψ : Register) : Prop :=
  ∃ (l : ℕ) (g : Fin l → Register), (∀ i, g i ∈ S) ∧ Ordinary g ψ

def REGS (T S : Set Register) : Prop := ∀ ψ ∈ T, FromSet S ψ

def MREGS (T S : Set Register) : Prop :=
  REGS T S ∧ ∀ U : Set Register, REGS T U → Cardinal.mk S ≤ Cardinal.mk U

def ThreeQubits : Set Register :=
  range (fun ψ : Vectors Bool Bool Bool => wire ψ.val ψ.property)

def Supported (g : Fin k → Register) (d : Overlap) : Prop :=
  ∃ z, evalRates measureE g z = fun p => measureE p (family d)

theorem net_supported {g : Fin k → Register} {d : Overlap} {z : Fin k → ℝ}
    (h : NetTwoSided g (family d) z) : Supported g d :=
  ⟨z,funext fun p => (equation20_net h p).symm⟩

/-- A change of list aggregates all coefficients of the same entry. -/
theorem supported_sublist {l : ℕ} {g : Fin k → Register} {a : Fin l → Register}
    {d : Overlap} (ha : ∀ i, a i ∈ range g) (h : Supported a d) : Supported g d := by
  choose j hj using ha
  obtain ⟨z,hz⟩ := h
  refine ⟨fun i => ∑ t, if i = j t then z t else 0,?_⟩
  rw [← hz]
  ext p
  change (∑ i, (∑ t, if i = j t then z t else 0) * measureE p (g i)) =
    ∑ t, z t * measureE p (a t)
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp [hj]

theorem supported_count (g : Fin k → Register) :
    Finite {d // Supported g d} ∧ Nat.card {d // Supported g d} ≤ k := by
  let I := {d // Supported g d}
  have hs (i : I) : ∃ z, evalRates measureE g z = fun p => measureE p (family i.val) :=
    i.property
  choose z hz using hs
  have hi : LinearIndependent ℝ z := by
    apply LinearIndependent.of_comp (evalRates measureE g)
    rw [show evalRates measureE g ∘ z =
        (fun d p => measureE p (family d)) ∘ (Subtype.val : I → Overlap) from funext hz]
    exact measure_independent.comp _ Subtype.val_injective
  let : Finite I := hi.finite
  let := Fintype.ofFinite I
  refine ⟨inferInstance, ?_⟩
  simpa only [Nat.card_eq_fintype_card,Module.finrank_pi,Fintype.card_fin] using
    hi.fintype_card_le_finrank

theorem supported_miss (g : Fin k → Register) :
    ∃ i : Fin (k+1), ¬ Supported g (testPoint i) := by
  by_contra! h
  obtain ⟨hf,hk⟩ := supported_count g
  let I := {d // Supported g d}
  let f : Fin (k+1) → I := fun i => ⟨testPoint i,h i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hh : ((i.val:ℝ) + 1) / ((k:ℝ) + 2) = ((j.val:ℝ) + 1) / ((k:ℝ) + 2) :=
      congrArg (fun z : I => z.val.val) hij
    have he := add_right_cancel (div_left_inj' (by positivity : (k:ℝ)+2 ≠ 0) |>.mp hh)
    exact Fin.ext (by exact_mod_cast he)
  have hc := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hc
  exact (Nat.not_succ_le_self k) (hc.trans hk)

theorem net_count (g : Fin k → Register) :
    Finite {d // ∃ z, NetTwoSided g (family d) z} ∧
    Nat.card {d // ∃ z, NetTwoSided g (family d) z} ≤ k := by
  obtain ⟨hf,hk⟩ := supported_count g
  let f : {d // ∃ z, NetTwoSided g (family d) z} → {d // Supported g d} :=
    fun i => ⟨i.val,i.property.elim fun _ h => net_supported h⟩
  have hi : Function.Injective f := fun _ _ e => Subtype.ext
    (congrArg (fun i : {d // Supported g d} => i.val) e)
  exact ⟨Finite.of_injective f hi,(Nat.card_le_card_of_injective f hi).trans hk⟩

theorem missed_net (g : Fin k → Register) :
    ∃ i : Fin (k+1), ¬ ∃ z, NetTwoSided g (family (testPoint i)) z := by
  obtain ⟨i,hi⟩ := supported_miss g
  exact ⟨i,fun h => hi (h.elim fun _ hz => net_supported hz)⟩

theorem no_finite_regs {S : Set Register} (hs : S.Finite) : ¬ REGS ThreeQubits S := by
  intro h
  let := hs.fintype
  let e := Fintype.equivFin S
  let g (i) := (e.symm i).val
  obtain ⟨i,hi⟩ := supported_miss g
  let d := testPoint i
  have hd : family d ∈ ThreeQubits := ⟨⟨records d,records_unit d.property⟩,rfl⟩
  obtain ⟨l,a,ha,ho⟩ := h _ hd
  obtain ⟨z,hz⟩ := ordinary_net ho
  apply hi
  apply supported_sublist _ (net_supported hz)
  intro t
  exact ⟨e ⟨a t,ha t⟩,congrArg Subtype.val (e.symm_apply_apply _)⟩

end Mregs
end
end Repertoire

section Flags
/-! In a finite classical record each flag specifies its own three
dimensions. A terminal branch may also be omitted, as when only a
finite selection of events in a general instrument is requested. -/
noncomputable section
open Matrix Real Set Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

abbrev Format := ℕ × ℕ × ℕ
abbrev PureAt (d : Format) := Vectors (Fin d.1) (Fin d.2.1) (Fin d.2.2)
abbrev Block (d : Format) := Joint (Fin d.1) (Fin d.2.1) (Fin d.2.2)
def tripleAt {d : Format} (v : PureAt d) := wire v.val v.property

/-- A real linear test on the matrix of a flag. Its value on a pure
state is bounded above by the measure in this format. -/
abbrev Minorant (p : Parameter) (d : Format) := {D : Block d //
  (∀ v : PureAt d, expect D (ket v.val) ≤ readE p v) ∧
  ∃ c : ℝ, 0 ≤ c ∧ ∀ T : Block d, T.IsHermitian → |expect D T| ≤ c * halfTrace T}

variable {G : Type} [Fintype G] [DecidableEq G] {s : G → Format}

abbrev Flagged (s : G → Format) := (j : G) → Block (s j)
abbrev Device (A B C : Type) (s : G → Format) := Joint A B C →ₗ[ℝ] Flagged s

/-- Adaptive CP instruments. Every reported branch has the format of
its own label. Unreported branches contribute zero to the subinstrument. -/
inductive FlagCircuit {G : Type} [DecidableEq G] (s : G → Format) :
    {A B C : Type} → [Fintype A] → [Fintype B] → [Fintype C] →
    [DecidableEq A] → [DecidableEq B] → [DecidableEq C] → Device A B C s → Prop where
  | done (j : G) {N : Device (Fin (s j).1) (Fin (s j).2.1) (Fin (s j).2.2) s}
      (h : ∀ T, N T = Pi.single j T) : FlagCircuit s N
  | drop {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] : FlagCircuit s (0 : Device A B C s)
  | applyA {A B C D J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {N : Device A B C s} (Φ : J → Channel A D) (h : Operation Φ)
      (L : J → Device D B C s) (sub : ∀ j, FlagCircuit s (L j))
      (he : ∀ T, N T = ∑ j, L j (onA (Φ j) T)) : FlagCircuit s N
  | applyB {A B C D J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {N : Device A B C s} (Φ : J → Channel B D) (h : Operation Φ)
      (L : J → Device A D C s) (sub : ∀ j, FlagCircuit s (L j))
      (he : ∀ T, N T = ∑ j, L j (onB (Φ j) T)) : FlagCircuit s N
  | applyC {A B C D J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {N : Device A B C s} (Φ : J → Channel C D) (h : Operation Φ)
      (L : J → Device A B D s) (sub : ∀ j, FlagCircuit s (L j))
      (he : ∀ T, N T = ∑ j, L j (onC (Φ j) T)) : FlagCircuit s N

def flagScore {p : Parameter} (D : ∀ j, Minorant p (s j)) (M : Flagged s) :=
  ∑ j, expect (D j).val (M j)

def FlagBound (x : Register) (M : Flagged s) : Prop :=
  (∀ j, (M j).PosSemidef) ∧ ∀ (p : Parameter) (D : ∀ j, Minorant p (s j)),
    flagScore D M ≤ measureE p x

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {x : Register}

omit [DecidableEq G] in
theorem flag_mix {u : I → Register} {w : I → ℝ} {M : I → Flagged s}
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (h : LocalMove w x u)
    (ho : ∀ i, FlagBound (u i) (M i)) : FlagBound x (∑ i, w i • M i) := by
  constructor
  · intro j
    rw [Finset.sum_apply]
    exact posSemidef_sum _ fun i _ => ((ho i).1 j).smul (hw i)
  · intro p L
    apply le_trans _ (move_measure p hw ht h)
    simp only [flagScore,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((ho i).2 p L) (hw i)

omit [DecidableEq G] in
theorem flag_fork (x : Register) (T : J → Joint A B C) (V : J × I → Triple A B C)
    (hs : (∑ j, (T j).trace).re = 1)
    (hr : ∀ j, T j = ∑ i, ket (V (j,i)))
    (hm : ∀ (φ : J × I → Triple A B C) (h : ∀ i, unitVec (φ i)),
      (∀ i, V i = √(born (V i)) • φ i) →
      LocalMove (fun i => born (V i)) x (fun i => wire (φ i) (h i)))
    (N : J → Device A B C s)
    (hn : ∀ j (ψ : Triple A B C) (h : unitVec ψ), FlagBound (wire ψ h) (N j (ket ψ))) :
    FlagBound x (∑ j, N j (T j)) := by
  have ht : ∑ i, born (V i) = 1 := by
    simpa only [hr,trace_sum,Complex.re_sum,born,Fintype.sum_prod_type] using hs
  obtain ⟨φ,h,hv⟩ := normalize_branches ht
  have he : ∑ j, N j (T j) = ∑ i : J × I, born (V i) • N i.1 (ket (φ i)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [hr,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_smul,← ket_scale (born_nonneg (V (j,i)))]
    have hu : V (j,i) = ((√(born (V (j,i)))) : ℂ) • φ (j,i) := by
      apply Eq.trans (hv _)
      ext; simp [Complex.real_smul]
    exact congrArg (fun m => N j (ket m)) hu
  rw [he]
  exact flag_mix (fun i => born_nonneg _) ht (hm φ h hv) (fun i => hn i.1 _ (h i))


omit [DecidableEq G] in
theorem flagA {ψ : Triple A B C} (h : unitVec ψ) {Φ : J → Channel A D} (hop : Operation Φ)
    (N : J → Device D B C s)
    (hn : ∀ j (φ : Triple D B C) (g : unitVec φ), FlagBound (wire φ g) (N j (ket φ))) :
    FlagBound (wire ψ h) (∑ j, N j (onA (Φ j) (ket ψ))) := by
  obtain ⟨K,hK,he⟩ := operation_kraus hop
  refine flag_fork _ _ (fun i => leftAct (K i) * ψ) ?_ (fun j => liftA ψ (he j)) ?_ N hn
  · rw [trace_onA hop]; exact (whole_state h).tr
  · intro φ g hg
    exact .first _ hK h g hg

omit [DecidableEq G] in
theorem flagB {ψ : Triple A B C} (h : unitVec ψ) {Φ : J → Channel B D} (hop : Operation Φ)
    (N : J → Device A D C s)
    (hn : ∀ j (φ : Triple A D C) (g : unitVec φ), FlagBound (wire φ g) (N j (ket φ))) :
    FlagBound (wire ψ h) (∑ j, N j (onB (Φ j) (ket ψ))) := by
  obtain ⟨K,hK,he⟩ := operation_kraus hop
  refine flag_fork _ _ (fun i => rightAct (K i) * ψ) ?_ (fun j => liftB ψ (he j)) ?_ N hn
  · rw [trace_onB hop]; exact (whole_state h).tr
  · intro φ g hg
    exact .second _ hK h g hg

omit [DecidableEq G] in
theorem flagC {ψ : Triple A B C} (h : unitVec ψ) {Φ : J → Channel C D} (hop : Operation Φ)
    (N : J → Device A B D s)
    (hn : ∀ j (φ : Triple A B D) (g : unitVec φ), FlagBound (wire φ g) (N j (ket φ))) :
    FlagBound (wire ψ h) (∑ j, N j (onC (Φ j) (ket ψ))) := by
  obtain ⟨K,hK,he⟩ := operation_kraus hop
  refine flag_fork _ _ (fun i => ψ * (conjug (K i))ᴴ) ?_ (fun j => liftC ψ (he j)) ?_ N hn
  · rw [trace_onC hop]; exact (whole_state h).tr
  · intro φ g hg
    exact .third _ (conjug_complete hK) h g hg


theorem flag_circuit {N : Device A B C s} (hc : FlagCircuit s N) :
    ∀ (ψ : Triple A B C) (h : unitVec ψ), FlagBound (wire ψ h) (N (ket ψ)) := by
  induction hc with
  | done j he =>
    intro ψ h
    rw [he]
    constructor
    · intro i
      by_cases hij : i = j
      · subst i; rw [Pi.single_eq_same]; exact ket_ps _
      rw [Pi.single_eq_of_ne hij]; exact .zero
    · intro p L
      rw [flagScore,Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]
        exact (L j).property.1 ⟨ψ,h⟩
      · intro i _ hij
        rw [Pi.single_eq_of_ne hij,map_zero]
      · simp
  | drop =>
    intro ψ h
    rw [LinearMap.zero_apply]
    refine ⟨fun _ => .zero,fun p L => ?_⟩
    simpa [flagScore] using (measure_bounds p (wire ψ h)).1
  | applyA Φ hΦ L _ he ih =>
    intro ψ h
    rw [he]
    exact flagA h hΦ L ih
  | applyB Φ hΦ L _ he ih =>
    intro ψ h
    rw [he]
    exact flagB h hΦ L ih
  | applyC Φ hΦ L _ he ih =>
    intro ψ h
    rw [he]
    exact flagC h hΦ L ih

/-- Trace closure for all requested blocks simultaneously. -/
def FlagLimit (x : Register) (M : Flagged s) : Prop :=
  (∀ j, (M j).PosSemidef) ∧ ∀ η : ℝ, 0 < η →
    ∃ (u : Input) (_ : reg u = x) (N : Device u.A u.B u.C s),
      FlagCircuit s N ∧ ∀ j, halfTrace (M j - N (ket u.ψ) j) ≤ η

theorem flag_limit_bound {M : Flagged s} (h : FlagLimit x M) : FlagBound x M := by
  refine ⟨h.1,fun p L => ?_⟩
  choose c hc hL using fun j => (L j).property.2
  have hh (η : ℝ) (he : 0 < η) : flagScore L M ≤ measureE p x + (∑ j, c j) * η := by
    obtain ⟨u,rfl,N,hn,hm⟩ := h.2 η he
    have hb := flag_circuit hn u.ψ u.unit
    apply le_trans _ (add_le_add (hb.2 p L) le_rfl)
    rw [flagScore,flagScore,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have hd := (h.1 j).isHermitian.sub (hb.1 j).isHermitian
    have hv := (le_abs_self _).trans ((hL j _ hd).trans
      (mul_le_mul_of_nonneg_left (hm j) (hc j)))
    rw [map_sub] at hv
    exact sub_le_iff_le_add'.mp hv
  have ht : Tendsto (fun t : ℝ => measureE p x + (∑ j, c j) * t) (𝓝[>] 0)
      (𝓝 (measureE p x + (∑ j, c j) * 0)) :=
    tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.const_mul _)
  rw [mul_zero,add_zero] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t ht => hh t ht)

end Mregs
end
end Flags

section SupportTests
/-! A lower bound linear in the unnormalised density matrix is preserved
even when the instrument forgets the Kraus labels. Such bounds approximate
the measure arbitrarily closely at every pure state. -/
noncomputable section
open Matrix Real Set Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {d : Format} {p : Parameter}

theorem trace_control {T : Block d} (h : T.IsHermitian) :
    |T.trace.re| ≤ (1+1) * halfTrace T := by
  let U := h.eigenvectorUnitary
  let r := h.eigenvalues
  have he : T = spect U r := by rw [spect_eq]; exact h.spectral_theorem
  rw [halfTrace,dite_eq_left h,mul_div_cancel₀ _ (by norm_num : (1:ℝ)+1 ≠ 0),
    show T.trace.re = (spect U r).trace.re from congrArg (fun t => t.trace.re) he,
    spect_trace]
  exact Finset.abs_sum_le_sum_abs _ _

def supportMatrix (v : PureAt d) (a b : ℝ) : Block d := a • ket v.val - b • (1 : Block d)

theorem support_eval (v : PureAt d) (a b : ℝ) (T : Block d) :
    expect (supportMatrix v a b) T = a * expect (ket v.val) T - b * T.trace.re := by
  change ((a • ket v.val - b • (1 : Block d)) * T).trace.re =
    a * (ket v.val * T).trace.re - b * T.trace.re
  rw [sub_mul,smul_mul_assoc,smul_mul_assoc,Matrix.one_mul,trace_sub,trace_smul,
    trace_smul,Complex.sub_re,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

theorem support_control (v : PureAt d) (a b : ℝ) (T : Block d) (h : T.IsHermitian) :
    |expect (supportMatrix v a b) T| ≤ ((|a|+|b|)*(1+1)) * halfTrace T := by
  rw [support_eval]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,mul_assoc,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (small_effect h (state_normal (whole_state v.property))) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (trace_control h) (abs_nonneg _))

theorem support_pure (v u : PureAt d) :
    expect (ket v.val) (ket u.val) = 1 - pureDist u.val v.val ^ 2 := by
  rw [(pure_distance_split (whole_state u.property) (whole_state v.property)).1,
    sub_sub_cancel,← (ket_overlap _ _).1,trace_mul_comm]
  rfl

theorem minorant_at (p : Parameter) (v : PureAt d) {ε : ℝ} (he : 0 < ε) :
    ∃ D : Minorant p d, expect D.val (ket v.val) = readE p v - ε := by
  obtain ⟨K,hK⟩ := test_cost (testable_measure (A := Fin d.1) (B := Fin d.2.1)
    (C := Fin d.2.2) p) he
  let a := readE p v + K
  let b := K + ε
  refine ⟨⟨supportMatrix v a b,?_,⟨(|a|+|b|)*(1+1),by positivity,support_control v a b⟩⟩,?_⟩
  · intro u
    rw [support_eval,support_pure,(whole_state u.property).tr]
    unfold a b
    linarith only [(abs_le.mp (hK u v)).1]
  · rw [support_eval,pure_survival v.property,(whole_state v.property).tr]
    unfold a b
    ring

theorem zero_minorant (p : Parameter) (d : Format) :
    ∃ D : Minorant p d, D.val = 0 := by
  refine ⟨⟨0,fun v => ?_,⟨0,le_rfl,fun T _ => ?_⟩⟩,rfl⟩
  · simpa [expect,tripleAt,readE] using (measure_bounds p (tripleAt v)).1
  · simp [expect]

variable {G : Type} [Fintype G] [DecidableEq G] {s : G → Format}

/-- Subnormalised pure outputs with flag-dependent local dimensions.
When all branches are retained, their weights sum to one. -/
def InstrumentFormats (x : Register) (w : G → ℝ) (v : ∀ j, PureAt (s j)) : Prop :=
  (∀ j, 0 ≤ w j) ∧ FlagLimit (s := s) x (fun j => w j • ket (v j).val)

theorem labelled_average_formats (p : Parameter) {x : Register} {w : G → ℝ}
    {v : ∀ j, PureAt (s j)} (h : InstrumentFormats x w v) :
    ∑ j, w j * measureE p (tripleAt (v j)) ≤ measureE p x := by
  have ha (ε : ℝ) (he : 0 < ε) :
      ∑ j, w j * measureE p (tripleAt (v j)) ≤ measureE p x + (∑ j, w j) * ε := by
    choose L hL using fun j => minorant_at p (v j) he
    have hb := (flag_limit_bound h.2).2 p L
    simp only [flagScore,map_smul,smul_eq_mul,hL,mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul] at hb
    exact sub_le_iff_le_add.mp hb
  have ht : Tendsto (fun t : ℝ => measureE p x + (∑ j, w j) * t) (𝓝[>] 0)
      (𝓝 (measureE p x + (∑ j, w j) * 0)) :=
    tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.const_mul _)
  rw [mul_zero,add_zero] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t ht => ha t ht)

end Mregs
end
end SupportTests

section OutcomeLaw
/-! Measurable pure outputs. For any finite family of disjoint requested
events, each in a specified format, retain the corresponding
subnormalised blocks. No common output space or dimension bound. -/
noncomputable section
open Matrix Real Set Filter Topology MeasureTheory TopologicalSpace
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

abbrev PureOutput := Σ d : Format, PureAt d
def outputReg (y : PureOutput) := tripleAt y.2

/-- Zero outside the specified summand of the disjoint union. -/
def observation (d : Format) (D : Block d) (y : PureOutput) : ℝ :=
  if h : y.1 = d then expect D (ket (show PureAt d from h ▸ y.2).val) else 0

theorem observation_same (d : Format) (D : Block d) (v : PureAt d) :
    observation d D ⟨d,v⟩ = expect D (ket v.val) := by
  simp [observation]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x : Register} {Y : Ω → PureOutput}

/-- Measurability of all block coordinates and trace closure with any
finite classical record. The matrix integral is specified by testing
against every matrix, independently of any entanglement measure. -/
def GeneralLOCC (x : Register) (μ : Measure Ω) (Y : Ω → PureOutput) : Prop :=
  (∀ d, MeasurableSet {ω | (Y ω).1 = d}) ∧
  (∀ d (D : Block d), Measurable fun ω => observation d D (Y ω)) ∧
  ∀ {G : Type} [Fintype G] [DecidableEq G] (s : G → Format) (B : G → Set Ω),
    (∀ j, MeasurableSet (B j)) → Pairwise (Function.onFun Disjoint B) →
    (∀ j, ∀ ω ∈ B j, (Y ω).1 = s j) →
    ∃ M : Flagged s, FlagLimit x M ∧ ∀ j (D : Block (s j)),
      IntegrableOn (fun ω => observation (s j) D (Y ω)) (B j) μ ∧
      expect D (M j) = ∫ ω in B j, observation (s j) D (Y ω) ∂μ

abbrev Probe (p : Parameter) := Σ d : Format, Minorant p d
def probeValue {p : Parameter} (L : Probe p) (y : PureOutput) := observation L.1 L.2.val y

theorem probe_le {p : Parameter} (L : Probe p) (y : PureOutput) :
    probeValue L y ≤ measureE p (outputReg y) := by
  rcases L with ⟨d,D⟩
  rcases y with ⟨e,v⟩
  by_cases h : e = d
  · subst e
    change observation d D.val ⟨d,v⟩ ≤ _
    rw [observation_same]
    exact D.property.1 v
  · change observation d D.val ⟨e,v⟩ ≤ _
    rw [observation,dite_eq_right h]
    exact (measure_bounds _ _).1

/-- For each format a countable set of matrix tests suffices. The zero
test lets us insist on nonnegative scores in the selected cells. -/
theorem probes_at (p : Parameter) (d : Format) :
    ∃ L : ℕ → Minorant p d, ∀ (v : PureAt d) (ε : ℝ), 0 < ε →
      ∃ n, 0 ≤ expect (L n).val (ket v.val) ∧
        readE p v - ε < expect (L n).val (ket v.val) := by
  let I := (Fin d.1 × Fin d.2.1) × Fin d.2.2
  let : SecondCountableTopology (Block d) :=
    inferInstanceAs (SecondCountableTopology (I → I → ℂ))
  let : SecondCountableTopology (Minorant p d) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨Z,hZ⟩ := zero_minorant p d
  let : Nonempty (Minorant p d) := ⟨Z⟩
  obtain ⟨f,hf⟩ := exists_dense_seq (Minorant p d)
  refine ⟨fun n => Nat.casesOn n Z f,?_⟩
  intro v ε he
  by_cases h : readE p v < ε
  · refine ⟨0,?_⟩
    change 0 ≤ expect Z.val (ket v.val) ∧ readE p v - ε < expect Z.val (ket v.val)
    simp [hZ,expect,sub_neg.mpr h]
  let g (D : Minorant p d) := expect D.val (ket v.val)
  have hg : Continuous g := by
    change Continuous (fun D : Minorant p d => (D.val * ket v.val).trace.re)
    exact Complex.continuous_re.comp
      ((continuous_subtype_val.matrix_mul continuous_const).matrix_trace)
  obtain ⟨L,hL⟩ := minorant_at p v (show 0 < ε/2 by positivity)
  have hh : readE p v - ε < g L := by unfold g; rw [hL]; linarith
  obtain ⟨n,hn⟩ := hf.exists_mem_open
    (isOpen_lt (continuous_const (y := readE p v - ε)) hg) ⟨L,hh⟩
  exact ⟨n+1,(sub_nonneg.mpr (le_of_not_gt h)).trans (le_of_lt hn),hn⟩

theorem countable_probes (p : Parameter) :
    ∃ L : ℕ → Probe p, ∀ (y : PureOutput) (ε : ℝ), 0 < ε →
      ∃ n, y.1 = (L n).1 ∧ 0 ≤ probeValue (L n) y ∧
        measureE p (outputReg y) - ε < probeValue (L n) y := by
  choose f hf using probes_at p
  obtain ⟨r,hr⟩ := exists_surjective_nat (Format × ℕ)
  let q (i : Format × ℕ) : Probe p := ⟨i.1,f i.1 i.2⟩
  refine ⟨q ∘ r,?_⟩
  rintro ⟨d,v⟩ ε he
  obtain ⟨i,hi⟩ := hf d v ε he
  obtain ⟨n,hn⟩ := hr (d,i)
  refine ⟨n,?_⟩
  simp only [Function.comp_apply]
  rw [hn]
  simp only [q,probeValue,observation_same,true_and]
  exact hi

theorem measurable_output (p : Parameter) (h : GeneralLOCC x μ Y) :
    Measurable fun ω => measureE p (outputReg (Y ω)) := by
  obtain ⟨L,hL⟩ := countable_probes p
  have hh (ω) : measureE p (outputReg (Y ω)) = ⨆ n, probeValue (L n) (Y ω) := by
    have hb : BddAbove (range fun n => probeValue (L n) (Y ω)) :=
      ⟨measureE p (outputReg (Y ω)),forall_mem_range.mpr fun n => probe_le _ _⟩
    apply le_antisymm _ (ciSup_le fun n => probe_le _ _)
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨n,_,_,hn⟩ := hL (Y ω) ε he
    exact sub_le_iff_le_add.mp (hn.le.trans (le_ciSup hb n))
  simp_rw [hh]
  exact Measurable.iSup fun n => h.2.1 _ (L n).2.val

end Mregs
end
end OutcomeLaw

section Exhaustion
/-! Select a countable measurable partition by the first sufficiently
accurate lower test in the correct format. Every finite subcollection
is controlled by the finite-flag theorem. Exhaustion proves integrability
as well as the inequality, even for unbounded output dimensions. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Mregs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x : Register} {Y : Ω → PureOutput}
  {p : Parameter} {ε : ℝ}

theorem partition_tests (p : Parameter) (h : GeneralLOCC x μ Y) (he : 0 < ε) :
    ∃ (L : ℕ → Probe p) (B : ℕ → Set Ω),
      (∀ i, MeasurableSet (B i)) ∧ Pairwise (Function.onFun Disjoint B) ∧
      (⋃ i, B i) = univ ∧ ∀ i, ∀ ω ∈ B i,
        (Y ω).1 = (L i).1 ∧ 0 ≤ probeValue (L i) (Y ω) ∧
        measureE p (outputReg (Y ω)) - ε < probeValue (L i) (Y ω) := by
  classical
  obtain ⟨L,hL⟩ := countable_probes p
  let P (ω : Ω) (i : ℕ) := (Y ω).1 = (L i).1 ∧ 0 ≤ probeValue (L i) (Y ω) ∧
    measureE p (outputReg (Y ω)) - ε < probeValue (L i) (Y ω)
  have hp (ω) : ∃ i, P ω i := hL _ ε he
  let k (ω) := Nat.find (hp ω)
  have hk : Measurable k := by
    apply measurable_find
    intro i
    have hi : Measurable (fun ω => probeValue (L i) (Y ω)) := h.2.1 _ _
    exact (h.1 _).inter ((measurableSet_le measurable_const hi).inter
      (measurableSet_lt ((measurable_output p h).sub measurable_const) hi))
  refine ⟨L,fun i => {ω | k ω = i},fun i => measurableSet_eq_fun hk measurable_const,?_,?_,?_⟩
  · intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (hi.symm.trans hj)
  · exact eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨k ω,rfl⟩
  · intro i ω hi
    change k ω = i at hi
    rw [← hi]
    exact Nat.find_spec (hp ω)

theorem partial_scores (h : GeneralLOCC x μ Y) (L : ℕ → Probe p) (B : ℕ → Set Ω)
    (hm : ∀ i, MeasurableSet (B i)) (hd : Pairwise (Function.onFun Disjoint B))
    (ht : ∀ i, ∀ ω ∈ B i, (Y ω).1 = (L i).1 ∧ 0 ≤ probeValue (L i) (Y ω) ∧
      measureE p (outputReg (Y ω)) - ε < probeValue (L i) (Y ω)) (t : Finset ℕ) :
    (∑ i ∈ t, ∫⁻ ω in B i, ENNReal.ofReal (measureE p (outputReg (Y ω)) - ε) ∂μ) ≤
      ENNReal.ofReal (measureE p x) := by
  let s : t → Format := fun i => (L i.val).1
  let D : ∀ i, Minorant p (s i) := fun i => (L i.val).2
  obtain ⟨M,hM,hval⟩ := h.2.2 s (fun i => B i.val) (fun i => hm i.val)
    (fun i j hij => hd (fun e => hij (Subtype.ext e))) (fun i ω hw => (ht _ ω hw).1)
  have hb := (flag_limit_bound hM).2 p D
  have hp (i : t) : 0 ≤ᵐ[μ.restrict (B i.val)] fun ω => probeValue (L i.val) (Y ω) :=
    (ae_restrict_mem (hm i.val)).mono fun ω hw => (ht _ ω hw).2.1
  have hv (i : t) : 0 ≤ expect (D i).val (M i) := by
    rw [(hval i _).2]
    exact integral_nonneg_of_ae (hp i)
  apply le_trans _ (ENNReal.ofReal_le_ofReal hb)
  rw [flagScore,ENNReal.ofReal_sum_of_nonneg (fun i _ => hv i),← Finset.sum_coe_sort]
  apply Finset.sum_le_sum
  intro i _
  rw [(hval i _).2,ofReal_integral_eq_lintegral_ofReal (hval i _).1 (hp i)]
  exact setLIntegral_mono' (hm i.val) fun ω hw =>
    ENNReal.ofReal_le_ofReal (ht _ ω hw).2.2.le

theorem exhaust_formats (p : Parameter) (h : GeneralLOCC x μ Y) (he : 0 < ε) :
    (∫⁻ ω, ENNReal.ofReal (measureE p (outputReg (Y ω)) - ε) ∂μ) ≤
      ENNReal.ofReal (measureE p x) := by
  obtain ⟨L,B,hm,hd,hu,ht⟩ := partition_tests p h he
  have hs := lintegral_iUnion (μ := μ) hm hd
    (fun ω => ENNReal.ofReal (measureE p (outputReg (Y ω)) - ε))
  rw [hu,Measure.restrict_univ,ENNReal.tsum_eq_iSup_sum] at hs
  rw [hs]
  exact iSup_le (partial_scores h L B hm hd ht)

theorem integral_bound [IsProbabilityMeasure μ] (p : Parameter) (h : GeneralLOCC x μ Y) :
    (∫⁻ ω, ENNReal.ofReal (measureE p (outputReg (Y ω))) ∂μ) ≤
      ENNReal.ofReal (measureE p x) := by
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hd _
  have he : (0:ℝ) < δ := NNReal.coe_pos.mpr hd
  have hh := exhaust_formats p h he
  let f (ω) := ENNReal.ofReal (measureE p (outputReg (Y ω)) - δ)
  have hi (ω) : ENNReal.ofReal (measureE p (outputReg (Y ω))) ≤ f ω + (δ : ENNReal) := by
    unfold f
    rw [ENNReal.ofReal_sub _ he.le,ENNReal.ofReal_coe_nnreal]
    exact le_tsub_add
  apply (lintegral_mono hi).trans
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
  exact add_le_add hh le_rfl

theorem average_integral_formats [IsProbabilityMeasure μ] (p : Parameter)
    (h : GeneralLOCC x μ Y) :
    Integrable (fun ω => measureE p (outputReg (Y ω))) μ ∧
    (∫ ω, measureE p (outputReg (Y ω)) ∂μ) ≤ measureE p x := by
  have hm : AEStronglyMeasurable (fun ω => measureE p (outputReg (Y ω))) μ :=
    (measurable_output p h).aestronglyMeasurable
  have hn : 0 ≤ᵐ[μ] (fun ω => measureE p (outputReg (Y ω))) :=
    Eventually.of_forall fun ω => (measure_bounds _ _).1
  have hb := integral_bound p h
  have hi := (hasFiniteIntegral_iff_ofReal hn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)
  have hg : Integrable (fun ω => measureE p (outputReg (Y ω))) μ := ⟨hm,hi⟩
  refine ⟨hg,?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (measure_bounds p x).1,
    ofReal_integral_eq_lintegral_ofReal hg hn]
  exact hb

end Mregs
end
end Exhaustion

section Tests
/-! The normalized class in Section 1.2 of the minted v2.0.0.
Coordinates in each format are the standard finite sets. -/
noncomputable section
open MeasureTheory
namespace Mregs

universe u

def formatDistance (y z : PureOutput) : ℝ :=
  if h : y.1 = z.1 then pureDist (show PureAt z.1 from h ▸ y.2).val z.2.val else 1

def scaledValue (E : Register → ℝ) (y : PureOutput) : ℝ :=
  E (outputReg y) / (1 + fullBits (Fin y.1.1) (Fin y.1.2.1) (Fin y.1.2.2))

def AsymptoticContinuity (E : Register → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y z : PureOutput,
    formatDistance y z < δ → |scaledValue E y - scaledValue E z| < ε

/-- The class of tests in Section 1.2. The finite and integral
inequalities include adaptive choices of all three output dimensions. -/
structure Tests (E : Register → ℝ) : Prop where
  normalized : E ghz = 1
  additive : ∀ x y, E (x+y) = E x + E y
  finite : ∀ x o, FiniteLOCC x o → average o E ≤ E x
  labelled : ∀ {G : Type} [Fintype G] [DecidableEq G] (s : G → Format)
    (x : Register) (w : G → ℝ) (v : ∀ j, PureAt (s j)), InstrumentFormats x w v →
      ∑ j, w j * E (tripleAt (v j)) ≤ E x
  general : ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Register) (Y : Ω → PureOutput), GeneralLOCC x μ Y →
      Integrable (fun ω => E (outputReg (Y ω))) μ ∧ (∫ ω, E (outputReg (Y ω)) ∂μ) ≤ E x
  continuous : AsymptoticContinuity E

theorem scaled_continuity (p : Parameter) : AsymptoticContinuity (measureE p) := by
  intro ε he
  obtain ⟨δ,hd,h⟩ := uniform_printed p (show 0 < ε/2 by positivity)
  refine ⟨min 1 δ,lt_min zero_lt_one hd,?_⟩
  rintro ⟨d,v⟩ ⟨e,w⟩ hv
  obtain ⟨h1,hδ⟩ := lt_min_iff.mp hv
  by_cases hde : d = e
  · subst e
    have hg : halfTrace (ket v.val - ket w.val) < δ := by
      rw [pure_half v.property w.property]
      simpa [formatDistance] using hδ
    let L := fullBits (Fin d.1) (Fin d.2.1) (Fin d.2.2)
    have hL : 0 < 1 + L := add_pos_of_pos_of_nonneg zero_lt_one
      (size_nonneg (whole_state v.property))
    change |readE p v / (1 + L) - readE p w / (1 + L)| < ε
    rw [← sub_div,abs_div,abs_of_pos hL,div_lt_iff₀ hL]
    exact (h v w hg).trans_lt (mul_lt_mul_of_pos_right (by linarith) hL)
  · simp [formatDistance,hde] at h1

theorem measure_tests (p : Parameter) : Tests.{u} (measureE p) where
  normalized := ghz_measure p
  additive := map_add _
  finite _ _ := locc_measure p
  labelled _ _ _ _ := labelled_average_formats p
  general _ _ _ _ := average_integral_formats p
  continuous := scaled_continuity p

end Mregs
end
end Tests

section Checks
/-! Boundary cases. The identity gives ordinary generation and a genuine
pure law for every format. A list of distinct family members attains
the bound, including the empty list. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace Mregs

theorem flag_exact {G : Type} [Fintype G] [DecidableEq G] {s : G → Format}
    {d : Format} (v : PureAt d)
    {N : Device (Fin d.1) (Fin d.2.1) (Fin d.2.2) s} (hc : FlagCircuit s N) :
    FlagLimit (tripleAt v) (N (ket v.val)) := by
  refine ⟨(flag_circuit hc v.val v.property).1,fun η he =>
    ⟨pack v.val v.property,rfl,N,hc,fun j => ?_⟩⟩
  change halfTrace (N (ket v.val) j - N (ket v.val) j) ≤ η
  rw [sub_self,half_zero]
  exact he.le

theorem identity_law (y : PureOutput) :
    GeneralLOCC (outputReg y) (Measure.dirac ()) (fun _ : Unit => y) := by
  classical
  refine ⟨fun d => measurableSet_eq_fun measurable_const measurable_const,
    fun _ _ => measurable_const,?_⟩
  intro G _ _ s B _ hd hs
  by_cases hu : ∃ j, () ∈ B j
  · obtain ⟨j,hj⟩ := hu
    obtain ⟨d,v⟩ := y
    have he : d = s j := hs j () hj
    subst d
    let N := LinearMap.single ℝ (fun i => Block (s i)) j
    refine ⟨_,flag_exact v (N := N) (.done j (fun _ => rfl)),fun i D =>
      ⟨(integrable_const _).integrableOn,?_⟩⟩
    by_cases hi : i = j
    · subst i
      rw [restrict_dirac,ite_eq_left hj,integral_dirac,observation_same]
      simp [N]
    · have hn : () ∉ B i := disjoint_left.mp (hd (Ne.symm hi)) hj
      rw [restrict_dirac,ite_eq_right hn,integral_zero_measure]
      simp [N,Pi.single_eq_of_ne hi]
  · push Not at hu
    refine ⟨0,flag_exact y.2 (s := s) .drop,fun i D =>
      ⟨(integrable_const _).integrableOn,?_⟩⟩
    rw [restrict_dirac,ite_eq_right (hu i),integral_zero_measure]
    simp

theorem identity_generates (T : Set Register) : REGS T T := by
  intro ψ hψ
  let g : Fin 1 → Register := fun _ => ψ
  let a (n : ℕ) (_ : Fin 1) := n
  have hr : Rates id a 1 := by
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [a,div_self (show (n : ℝ) ≠ 0 by positivity)]
  have hz : Rates (k := 1) id 0 0 := by
    intro i
    simp only [Pi.zero_apply,Nat.cast_zero,zero_div]; exact tendsto_const_nhds
  have hl : NetLeg id a 0 1 := by simpa using rates_net tendsto_id hr hz
  have ht (n : ℕ) : n • ψ = bundle g (a n) := by simp [bundle,a,g]
  exact ⟨1,g,fun _ => hψ,1,⟨id,a,hl,identity_arrow _ ht⟩,
    ⟨id,a,hl,identity_arrow _ (fun n => (ht n).symm)⟩⟩

theorem family_injective : Function.Injective family := by
  intro i j hij
  exact measure_independent.injective (funext fun p => congrArg (measureE p) hij)

theorem sharp_net {k : ℕ} (d : Fin k → Overlap) (h : Function.Injective d) :
    Nat.card {e // ∃ z, NetTwoSided (family ∘ d) (family e) z} = k := by
  obtain ⟨hf,hu⟩ := net_count (family ∘ d)
  let I := {e // ∃ z, NetTwoSided (family ∘ d) (family e) z}
  let f : Fin k → I := fun i => ⟨d i,listed_net (family ∘ d) i⟩
  have hi : Function.Injective f := fun _ _ e => h (congrArg (fun a : I => a.val) e)
  have hl := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hl
  exact le_antisymm hu hl


/-- Arbitrary bounded borrowing on each leg, with no gross limits. -/
theorem idle_loans (ψ : Register) (n m a b : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hm : Tendsto m atTop atTop) (ha : BddAbove (range fun j => (a j : ℝ) / n j))
    (hb : BddAbove (range fun j => (b j : ℝ) / m j)) :
    NetTwoSided (fun _ : Fin 1 => ψ) ψ 1 := by
  have leg (r c : ℕ → ℕ) (hr : Tendsto r atTop atTop)
      (hc : BddAbove (range fun j => (c j : ℝ) / r j)) :
      NetLeg (k := 1) r (fun j _ => r j + c j) (fun j _ => c j) 1 := by
    obtain ⟨C,hC⟩ := hc
    refine ⟨hr,fun i => ⟨1+C,?_⟩,fun _ => ⟨C,hC⟩,fun i => ?_⟩
    · rintro _ ⟨j,rfl⟩
      simp only [Nat.cast_add,add_div]
      exact add_le_add (div_self_le_one _) (hC (mem_range_self j))
    · apply tendsto_const_nhds.congr'
      filter_upwards [hr.eventually (eventually_gt_atTop 0)] with j hj
      change 0 < r j at hj
      simp [div_self (show (r j:ℝ) ≠ 0 by positivity)]
  refine ⟨⟨n,_,_,leg n a hn ha,identity_arrow _ ?_⟩,
          ⟨m,_,_,leg m b hm hb,identity_arrow _ ?_⟩⟩ <;> intro j <;> simp [bundle,add_smul]

/-- Borrow one copy of the first entry and produce one of the second. -/
theorem negative_rate (ψ : Register) :
    NetTwoSided ![ψ,ψ+ψ] ψ ![-1,1] := by
  let a (n : ℕ) := ![0,n]
  let b (n : ℕ) := ![n,0]
  have ha : Rates id a ![0,1] := by
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    fin_cases i <;> simp [a,div_self (show (n:ℝ) ≠ 0 by positivity)]
  have hb : Rates id b ![1,0] := by
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    fin_cases i <;> simp [b,div_self (show (n:ℝ) ≠ 0 by positivity)]
  have hl := rates_net tendsto_id ha hb
  rw [show (![0,1] - ![1,0] : Fin 2 → ℝ) = ![-1,1] by ext i; fin_cases i <;> simp] at hl
  have he (n : ℕ) : id n • ψ + bundle ![ψ,ψ+ψ] (b n) = bundle ![ψ,ψ+ψ] (a n) := by
    simp [bundle,a,b,Fin.sum_univ_succ,smul_add]
  exact ⟨⟨id,a,b,hl,identity_arrow _ he⟩,⟨id,a,b,hl,identity_arrow _ (fun n => (he n).symm)⟩⟩

end Mregs
end
end Checks

section MainResults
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
end
end MainResults
