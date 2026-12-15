import Mregs.Products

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
