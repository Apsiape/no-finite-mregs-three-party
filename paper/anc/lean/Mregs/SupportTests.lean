import Mregs.Flags

/-! A lower bound linear in the unnormalised density matrix is preserved
even when the instrument forgets the Kraus labels. Such bounds approximate
the measure arbitrarily closely at every pure state. -/
noncomputable section
open Matrix Real Set Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {d : Format} {p : Parameter}

theorem trace_control {T : Block d} (h : T.IsHermitian) :
    |T.trace.re| ≤ (1+1) * halfTrace T := by
  let U := h.eigenvectorUnitary
  let r := h.eigenvalues
  have he : T = spect U r := by rw [spect_eq]; exact h.spectral_theorem
  rw [halfTrace,dite_eq_left h,mul_div_cancel₀ _ (by norm_num : (1:ℝ)+1 ≠ 0),
    show T.trace.re = (spect U r).trace.re from congrArg (fun t => t.trace.re) he,
    spect_trace]
  exact Finset.abs_sum_le_sum_abs _ _

def supportMatrix (v : PureAt d) (a b : ℝ) : Block d := a • ket v.val - b • (1 : Block d)

theorem support_eval (v : PureAt d) (a b : ℝ) (T : Block d) :
    expect (supportMatrix v a b) T = a * expect (ket v.val) T - b * T.trace.re := by
  change ((a • ket v.val - b • (1 : Block d)) * T).trace.re =
    a * (ket v.val * T).trace.re - b * T.trace.re
  rw [sub_mul,smul_mul_assoc,smul_mul_assoc,Matrix.one_mul,trace_sub,trace_smul,
    trace_smul,Complex.sub_re,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

theorem support_control (v : PureAt d) (a b : ℝ) (T : Block d) (h : T.IsHermitian) :
    |expect (supportMatrix v a b) T| ≤ ((|a|+|b|)*(1+1)) * halfTrace T := by
  rw [support_eval]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,mul_assoc,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (small_effect h (state_normal (whole_state v.property))) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (trace_control h) (abs_nonneg _))

theorem support_pure (v u : PureAt d) :
    expect (ket v.val) (ket u.val) = 1 - pureDist u.val v.val ^ 2 := by
  rw [(pure_distance_split (whole_state u.property) (whole_state v.property)).1,
    sub_sub_cancel,← (ket_overlap _ _).1,trace_mul_comm]
  rfl

theorem minorant_at (p : Parameter) (v : PureAt d) {ε : ℝ} (he : 0 < ε) :
    ∃ D : Minorant p d, expect D.val (ket v.val) = readE p v - ε := by
  obtain ⟨K,hK⟩ := test_cost (testable_measure (A := Fin d.1) (B := Fin d.2.1)
    (C := Fin d.2.2) p) he
  let a := readE p v + K
  let b := K + ε
  refine ⟨⟨supportMatrix v a b,?_,⟨(|a|+|b|)*(1+1),by positivity,support_control v a b⟩⟩,?_⟩
  · intro u
    rw [support_eval,support_pure,(whole_state u.property).tr]
    unfold a b
    linarith only [(abs_le.mp (hK u v)).1]
  · rw [support_eval,pure_survival v.property,(whole_state v.property).tr]
    unfold a b
    ring

theorem zero_minorant (p : Parameter) (d : Format) :
    ∃ D : Minorant p d, D.val = 0 := by
  refine ⟨⟨0,fun v => ?_,⟨0,le_rfl,fun T _ => ?_⟩⟩,rfl⟩
  · simpa [expect,tripleAt,readE] using (measure_bounds p (tripleAt v)).1
  · simp [expect]

variable {G : Type} [Fintype G] [DecidableEq G] {s : G → Format}

/-- Subnormalised pure outputs with flag-dependent local dimensions.
When all branches are retained, their weights sum to one. -/
def InstrumentFormats (x : Register) (w : G → ℝ) (v : ∀ j, PureAt (s j)) : Prop :=
  (∀ j, 0 ≤ w j) ∧ FlagLimit (s := s) x (fun j => w j • ket (v j).val)

theorem labelled_average_formats (p : Parameter) {x : Register} {w : G → ℝ}
    {v : ∀ j, PureAt (s j)} (h : InstrumentFormats x w v) :
    ∑ j, w j * measureE p (tripleAt (v j)) ≤ measureE p x := by
  have ha (ε : ℝ) (he : 0 < ε) :
      ∑ j, w j * measureE p (tripleAt (v j)) ≤ measureE p x + (∑ j, w j) * ε := by
    choose L hL using fun j => minorant_at p (v j) he
    have hb := (flag_limit_bound h.2).2 p L
    simp only [flagScore,map_smul,smul_eq_mul,hL,mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul] at hb
    exact sub_le_iff_le_add.mp hb
  have ht : Tendsto (fun t : ℝ => measureE p x + (∑ j, w j) * t) (𝓝[>] 0)
      (𝓝 (measureE p x + (∑ j, w j) * 0)) :=
    tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.const_mul _)
  rw [mul_zero,add_zero] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t ht => ha t ht)

end Mregs
