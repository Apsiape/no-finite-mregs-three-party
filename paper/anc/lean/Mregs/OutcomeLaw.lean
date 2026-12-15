import Mregs.SupportTests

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
