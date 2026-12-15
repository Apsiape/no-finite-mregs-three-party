import Mregs.Exhaustion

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
