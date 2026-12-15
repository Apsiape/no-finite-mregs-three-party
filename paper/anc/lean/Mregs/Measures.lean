import Mregs.Whole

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
