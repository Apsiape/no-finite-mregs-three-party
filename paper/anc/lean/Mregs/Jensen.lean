import Mregs.Exact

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
