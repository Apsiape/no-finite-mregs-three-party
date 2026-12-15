import Mregs.Profile
import Mregs.Accounting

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
