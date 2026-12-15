import Mregs.Coarse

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
