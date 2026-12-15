import Mregs.Quadratic

/-! Finite data processing with an arbitrary classical output flag.
Several Kraus operators may contribute to the same flag. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq J] {K : I → Matrix (C × D) (A × B) ℂ} {R T : Op A B}
  (f : I → J)

def output (K : I → Matrix (C × D) (A × B) ℂ) (R : Op A B) (j : J) :=
  ∑ i : I with f i = j, pushOp (K i) R

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [Fintype J] in
theorem output_ps (h : R.PosSemidef) (j : J) : (output f K R j).PosSemidef :=
  posSemidef_sum _ fun _i _ => push_psd _ h

omit [DecidableEq C] [DecidableEq D] in
theorem output_tr (hK : Complete K) (R : Op A B) :
    ∑ j, (output f K R j).trace.re = R.trace.re := by
  simp only [output,trace_sum,Finset.sum_fiberwise,← Complex.re_sum,push_trace hK]

def pullTest (hK : Complete K) (n : J → Measurement C D) : Measurement A B where
  I := Σ j, (n j).I
  E u := ∑ i : I with f i = u.1, (K i)ᴴ * (n u.1).E u.2 * K i
  t u := (n u.1).t u.2
  ps u := posSemidef_sum _ fun i _ => ((n u.1).ps u.2).conjTranspose_mul_mul_same (K i)
  nn u := (n u.1).nn u.2
  total := by
    rw [Fintype.sum_sigma]
    refine Eq.trans (Finset.sum_congr rfl (g := fun j => ∑ i : I with f i = j, (K i)ᴴ * K i)
      (fun j _ => ?_)) ?_
    · change (∑ y : (n j).I, ∑ i : I with f i = j, (K i)ᴴ * (n j).E y * K i) = _
      rw [Finset.sum_comm]
      simp only [← Matrix.sum_mul,← Matrix.mul_sum,(n j).total,Matrix.mul_one]
    · rw [Finset.sum_fiberwise]; exact hK

theorem pull_prob (hK : Complete K) (R : Op A B) (n : J → Measurement C D) (j : J) (k : (n j).I) :
    expect R ((pullTest f hK n).E ⟨j,k⟩) = expect (output f K R j) ((n j).E k) := by
  change (R * ∑ i : I with f i = j, (K i)ᴴ * (n j).E k * K i).trace.re =
    (output f K R j * (n j).E k).trace.re
  simp only [output,push_apply,Finset.mul_sum,Finset.sum_mul,trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ (K i)]
  simp only [Matrix.mul_assoc]

theorem pull_score (hK : Complete K) (R : Op A B) (n : J → Measurement C D) :
    score (expect R) (pullTest f hK n) = ∑ j, score (expect (output f K R j)) (n j) := by
  unfold score
  erw [Fintype.sum_sigma (α := fun j => (n j).I)]
  simp only [pull_prob,Finset.sum_neg_distrib]
  rfl

theorem pull_resolv (hK : Complete K) (R : Op A B) (n : J → Measurement C D) (a : ℝ) :
    expect R (resolv (pullTest f hK n) a) =
      ∑ j, expect (output f K R j) (resolv (n j) a) := by
  rw [resolv,map_sum]
  erw [Fintype.sum_sigma (α := fun j => (n j).I)]
  simp only [map_smul,smul_eq_mul,pull_prob,resolv,map_sum]
  rfl

omit [DecidableEq C] [DecidableEq D] in
theorem flag_bound (hK : Complete K) {a : ℝ} (ha : 0 < a) (hR : R.PosSemidef)
    (hT : T.PosSemidef) {X : Op A B} (hX : X*T + a • (R*X) = R) (Y : J → Op C D) :
    2 * ∑ j, (output f K R j * Y j).trace.re ≤ (R*X).trace.re +
      ∑ j, energy (output f K R j) (output f K T j) a (Y j) := by
  have aux (g : I → J → ℝ) : ∑ j, ∑ i : I with f i = j, g i j = ∑ i, g i (f i) := by
    rw [← Finset.sum_fiberwise Finset.univ f (fun i => g i (f i))]
    apply Finset.sum_congr rfl
    exact fun j _ => Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have h := channel_contraction hK ha hR hT hX (fun i => Y (f i))
  simp only [output,energy,quad,Finset.mul_sum,Finset.sum_mul,trace_sum,Complex.re_sum,
    Finset.sum_add_distrib] at h ⊢
  rw [aux (fun i j => 2 * (pushOp (K i) R * Y j).trace.re),
    aux (fun i j => (Y j * pushOp (K i) T * (Y j)ᴴ).trace.re),
    aux (fun i j => a * ((Y j)ᴴ * pushOp (K i) R * (Y j)ᴴᴴ).trace.re)]
  exact h


/-- Data processing with the flag retained, for all finite Kraus families.
The comparison matrices may be rank deficient and need not have trace one. -/
theorem data_processing (hK : Complete K) (s : Spectrum A B) (hs : State (density s))
    {m : Measurement A B} (hm : Sharp m) (hc : covers (expect (density s)) m)
    (u : J → Spectrum C D) (n : J → Measurement C D) (hn : ∀ j, Sharp (n j))
    (hr : ∀ j, output f K (density s) j = density (u j))
    (ht : ∀ j, output f K (candidate m) j = candidate (n j)) :
    (∀ j, covers (expect (density (u j))) (n j)) ∧
    ∑ j, (score (expect (density (u j))) (n j) - shannon (u j).r) ≤
      score (expect (density s)) m - shannon s.r := by
  let z j := ratioTest (u j) (n j)
  have hT : (candidate m).PosSemidef :=
    posSemidef_sum _ fun i _ => (m.ps i).smul (m.nn i)
  have hb (a : ℝ) (ha : 0 < a) :
      expect (density s) (resolv (pullTest f hK z) a) ≤
      expect (density s) (resolv (ratioTest s m) a) := by
    have he := flag_bound f hK ha hs.ps hT (solve_equation s ha hm)
      (fun j => optimizer (u j) (n j) a)
    have hy (j) : energy (density (u j)) (candidate (n j)) a (optimizer (u j) (n j) a) =
        (density (u j) * optimizer (u j) (n j) a).trace.re := by
      have hh := output_ps f (K := K) hT j
      rw [ht] at hh
      exact energy_eq (density_ps _) hh (solve_equation _ ha (hn j))
    simp only [hr,ht,hy] at he
    rw [pull_resolv]
    simp only [hr,z,optimize_value]
    change ∑ j, (density (u j) * optimizer (u j) (n j) a).trace.re ≤
      (density s * optimizer s m a).trace.re
    linarith only [he]
  obtain ⟨hc',hle⟩ := score_of_resolv (state_normal hs) ((ratio_covers s).mpr hc) hb
  have hout (j) : covers (expect (density (u j))) (n j) := by
    apply (ratio_covers _).mp
    intro k hk
    rw [← hr,← pull_prob f hK (density s) z]
    exact hc' ⟨j,k⟩ hk
  refine ⟨hout,?_⟩
  rw [pull_score,ratio_score s hc] at hle
  simpa only [hr,z,ratio_score _ (hout _)] using hle

end Mregs
