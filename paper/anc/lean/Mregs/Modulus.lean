import Mregs.Size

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
