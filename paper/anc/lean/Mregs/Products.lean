import Mregs.Channels

/-! Products of comparison measurements. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {p : ℝ} {R T : Op A B} {S U : Op C D}

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem trace_grouped (R : Op A B) (S : Op C D) :
    (grouped R S).trace = R.trace * S.trace := by
  simp only [trace,diag_apply,grouped,of_apply,Fintype.sum_prod_type,Finset.sum_mul_sum]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem grouped_mul (R T : Op A B) (S U : Op C D) :
    grouped R S * grouped T U = grouped (R*T) (S*U) := by
  ext
  simp only [grouped,of_apply,mul_apply,Fintype.sum_prod_type,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem grouped_one :
    grouped (1 : Op A B) (1 : Op C D) = 1 := by
  ext ⟨⟨i,j⟩,⟨k,l⟩⟩ ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [grouped,one_apply,mul_ite]
  split_ifs <;> simp_all

omit [DecidableEq A] [DecidableEq B] in
theorem trace_real (h : R.PosSemidef) : R.trace = (R.trace.re : ℂ) := by
  exact Complex.ext rfl (Complex.nonneg_iff.mp h.trace_nonneg).2.symm

omit [DecidableEq A] [DecidableEq B] in
theorem trace_pair_real (h : R.PosSemidef) (g : T.PosSemidef) :
    (R*T).trace = ((R*T).trace.re : ℂ) := by
  classical
  obtain ⟨K,hk⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp g.nonneg
  rw [hk,← mul_assoc,trace_mul_cycle,star_eq_conjTranspose]
  exact trace_real (h.mul_mul_conjTranspose_same K)

theorem expect_grouped (hR : R.PosSemidef) (hS : S.PosSemidef)
    (hT : T.PosSemidef) (hU : U.PosSemidef) :
    expect (grouped R S) (grouped T U) = expect R T * expect S U := by
  change (grouped R S * grouped T U).trace.re = _
  rw [grouped_mul,trace_grouped,trace_pair_real hR hT,trace_pair_real hS hU,
    ← Complex.ofReal_mul,Complex.ofReal_re]
  rfl

structure State (R : Op A B) : Prop where
  ps : R.PosSemidef
  tr : R.trace.re = 1

omit [DecidableEq A] [DecidableEq B] in
theorem state_trace (h : State R) : R.trace = 1 := by
  rw [trace_real h.ps,h.tr,Complex.ofReal_one]

theorem state_normal (h : State R) : Normal (expect R) := expect_normal h.ps h.tr

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem state_product (h : State R) (g : State S) : State (grouped R S) :=
  ⟨grouped_psd h.ps g.ps,by rw [trace_grouped,state_trace h,state_trace g,mul_one,Complex.one_re]⟩

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] in
theorem grouped_sums {I J : Type} [Fintype I] [Fintype J] (R : I → Op A B) (S : J → Op C D) :
    ∑ ij : I × J, grouped (R ij.1) (S ij.2) = grouped (∑ i, R i) (∑ j, S j) := by
  ext
  simp only [grouped,of_apply,Matrix.sum_apply,Finset.sum_mul_sum,Fintype.sum_prod_type]

def pairTest (m : Measurement A B) (n : Measurement C D) : Measurement (A × C) (B × D) where
  I := m.I × n.I
  E i := grouped (m.E i.1) (n.E i.2)
  t i := m.t i.1 * n.t i.2
  ps i := grouped_psd (m.ps _) (n.ps _)
  nn i := mul_nonneg (m.nn _) (n.nn _)
  total := by rw [grouped_sums,m.total,n.total,grouped_one]

theorem pair_candidate (m : Measurement A B) (n : Measurement C D) :
    candidate (pairTest m n) = grouped (candidate m) (candidate n) := by
  rw [candidate,candidate,candidate,← grouped_sums]
  apply Finset.sum_congr rfl
  intro i _
  ext
  simp only [pairTest,grouped,of_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul]
  ring


theorem pair_valid (hp : 1 ≤ p) (hR : State R) (hS : State S)
    {m : Measurement A B} {n : Measurement C D}
    (hm : allowed p (expect R) m) (hn : allowed p (expect S) n) :
    allowed p (expect (grouped R S)) (pairTest m n) := by
  constructor
  · rw [pair_candidate]
    exact grouped_ball hp hm.1 hn.1
  · rintro ⟨i,j⟩ h
    change expect _ (grouped (m.E i) (n.E j)) = 0
    rw [expect_grouped hR.ps hS.ps (m.ps _) (n.ps _)]
    change m.t i * n.t j = 0 at h
    exact mul_eq_zero.mpr ((mul_eq_zero.mp h).imp (hm.2 i) (hn.2 j))

theorem pair_score (hR : State R) (hS : State S) {m : Measurement A B} {n : Measurement C D}
    (hm : covers (expect R) m) (hn : covers (expect S) n) :
    score (expect (grouped R S)) (pairTest m n) = score (expect R) m + score (expect S) n := by
  have hterm (i : m.I) (j : n.I) :
      expect (grouped R S) (grouped (m.E i) (n.E j)) * bits (m.t i * n.t j) =
      (expect R (m.E i) * bits (m.t i)) * expect S (n.E j) +
      expect R (m.E i) * (expect S (n.E j) * bits (n.t j)) := by
    rw [expect_grouped hR.ps hS.ps (m.ps _) (n.ps _)]
    by_cases hi : m.t i = 0
    · simp [hm i hi]
    by_cases hj : n.t j = 0
    · simp [hn j hj]
    rw [bits,bits,bits,Real.log_mul hi hj]
    ring
  unfold score
  erw [Fintype.sum_prod_type (α₁ := m.I) (α₂ := n.I)]
  simp only [pairTest,hterm,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    prob_total (state_normal hR),prob_total (state_normal hS),one_mul,mul_one,neg_add]

theorem marginal_subadd (hp : p ∈ Ioc (1:ℝ) 2) (hR : State R) (hS : State S) :
    marginal p (expect (grouped R S)) ≤ marginal p (expect R) + marginal p (expect S) := by
  rw [marginal_eq,marginal_eq,marginal_eq,spectral_reduction (state_normal (state_product hR hS)) hp,
    spectral_reduction (state_normal hR) hp,spectral_reduction (state_normal hS) hp]
  apply sub_le_iff_le_add.mp
  apply le_cross
  intro m hm
  rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
  apply le_cross
  intro n hn
  have he := cross_le hp (state_normal (state_product hR hS)) (pair_valid hp.1.le hR hS hm hn)
  rw [pair_score hR hS hm.2 hn.2] at he
  linarith

end Mregs
