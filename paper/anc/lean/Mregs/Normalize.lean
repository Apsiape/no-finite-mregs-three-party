import Mregs.Processing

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
