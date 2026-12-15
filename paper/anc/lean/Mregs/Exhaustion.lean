import Mregs.OutcomeLaw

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
