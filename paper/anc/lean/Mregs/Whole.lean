import Mregs.GHZ

/-! State-space continuity and whole-output error. The distance on register
classes is an infimum over aligned representatives. Physical comparisons
use the actual vector labels and the entire output density matrix. -/
noncomputable section
open Matrix Real Set Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

def distances (x y : Register) : Set ℝ :=
  insert 1 {t | ∃ (u : Input) (φ : Triple u.A u.B u.C) (h : unitVec φ),
    x = reg u ∧ y = wire φ h ∧ pureDist u.ψ φ = t}

def gap (x y : Register) := sInf (distances x y)

theorem gap_nonneg (x y : Register) : 0 ≤ gap x y := by
  apply le_csInf (s := distances x y) ⟨1,Or.inl rfl⟩
  rintro t (rfl|⟨u,φ,h,_,_,rfl⟩)
  · exact zero_le_one
  · exact Real.sqrt_nonneg _

theorem uniform_measure (p : Parameter) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : Register, width x = width y → gap x y ^ 2 < δ →
      |measureE p y - measureE p x| ≤ ε * (1 + width y) := by
  obtain ⟨d,hd,hh⟩ := penalty_uniform he
  refine ⟨min 1 d,lt_min zero_lt_one hd,?_⟩
  intro x y h hδ
  have hd' := lt_min zero_lt_one hd
  have hg : sInf (distances x y) < √(min 1 d) := by
    exact Real.lt_sqrt_of_sq_lt hδ
  obtain ⟨t,ht,ht'⟩ := exists_lt_of_csInf_lt (show (distances x y).Nonempty from ⟨1,Or.inl rfl⟩) hg
  rcases ht with rfl|⟨u,φ,g,rfl,rfl,rfl⟩
  · nlinarith [Real.sq_sqrt hd'.le,min_le_left (1:ℝ) d]
  have hv : 0 ≤ pureDist u.ψ φ := Real.sqrt_nonneg _
  have hr : pureDist u.ψ φ ^ 2 < d := by
    nlinarith [Real.sq_sqrt hd'.le,min_le_right (1:ℝ) d]
  rw [abs_sub_comm,← h]
  exact (measure_modulus p u.unit g).trans (hh _ _ (width_nonneg (reg u)) hv hr)

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem gap_le {ψ φ : Triple A B C} (h : unitVec ψ) (g : unitVec φ) :
    gap (wire ψ h) (wire φ g) ≤ pureDist ψ φ := by
  apply csInf_le (s := distances (wire ψ h) (wire φ g))
  · refine ⟨0,?_⟩
    rintro _ (rfl|⟨_,_,_,_,_,rfl⟩)
    · exact zero_le_one
    · exact Real.sqrt_nonneg _
  exact Or.inr ⟨pack ψ h,φ,g,rfl,rfl,rfl⟩

open Classical in
def halfTrace (T : Op A B) :=
  if h : T.IsHermitian then (∑ i, |h.eigenvalues i|) / (1+1) else (0:ℝ)

theorem halfTrace_effect {R S : Op A B} (h : State R) (g : State S) {ρ : Obs A B}
    (hn : Normal ρ) : ρ R - ρ S ≤ halfTrace (R-S) := by
  have hd := h.ps.isHermitian.sub g.ps.isHermitian
  let U := hd.eigenvectorUnitary
  let r := hd.eigenvalues
  have he : R-S = spect U r := by rw [spect_eq]; exact hd.spectral_theorem
  have ht : ∑ i, r i = 0 := by
    rw [← spect_trace U,← he,trace_sub,Complex.sub_re,h.tr,g.tr,sub_self]
  have hi (i) : (1+1) * (r i * ρ (proj U i)) ≤ |r i| + r i := by
    have hp := hn.pos _ (proj_psd U i)
    have hq := (expect_bound hn (proj_psd U i)).trans (proj_trace U i).le
    rcases le_total 0 (r i) with hh|hh
    · rw [abs_of_nonneg hh]
      nlinarith
    · rw [abs_of_nonpos hh]
      nlinarith
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,ht,add_zero] at hs
  rw [halfTrace,dite_eq_left hd,← map_sub,show ρ (R-S) = ρ (spect U r) from congrArg ρ he,spect,map_sum,le_div_iff₀' (by norm_num : (0:ℝ) < 1+1)]
  simpa only [map_smul,smul_eq_mul] using hs


structure Batch (A B C : Type) [Fintype A] [Fintype B] [Fintype C] where
  n : ℕ
  w : Fin n → ℝ
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  φ : Fin n → Triple A B C
  unit : ∀ i, unitVec (φ i)

def forget (o : Batch A B C) := ∑ i, o.w i • ket (o.φ i)

def outputList (o : Batch A B C) : Ensemble Register where
  n := o.n
  w := o.w
  state i := wire (o.φ i) (o.unit i)
  nonneg := o.nn
  total := o.total

theorem forget_state (o : Batch A B C) : State (forget o) := by
  refine ⟨posSemidef_sum _ fun i _ => (ket_ps _).smul (o.nn i),?_⟩
  simp only [forget,trace_sum,Complex.re_sum,trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    fun i => (whole_state (o.unit i)).tr,mul_one,o.total]

theorem pure_survival {ψ : Triple A B C} (h : unitVec ψ) : expect (ket ψ) (ket ψ) = 1 := by
  change (ket ψ * ket ψ).trace.re = _
  rw [ket_idem (whole_state h),(whole_state h).tr]

theorem batch_overlap (o : Batch A B C) {ψ : Triple A B C} (h : unitVec ψ) :
    ∑ i, o.w i * pureDist (o.φ i) ψ ^ 2 = 1 - expect (ket ψ) (forget o) := by
  have hi (i) : pureDist (o.φ i) ψ ^ 2 = 1 - expect (ket ψ) (ket (o.φ i)) := by
    rw [(pure_distance_split (whole_state (o.unit i)) (whole_state h)).1,
      ← (ket_overlap (o.φ i) ψ).1,trace_mul_comm]
    rfl
  simp only [hi,mul_sub,mul_one,Finset.sum_sub_distrib,o.total,forget,map_sum,map_smul,smul_eq_mul]

theorem whole_output (o : Batch A B C) {ψ : Triple A B C} (h : unitVec ψ) :
    ∑ i, (outputList o).w i * gap ((outputList o).state i) (wire ψ h) ^ 2 ≤
      halfTrace (ket ψ - forget o) := by
  have he := halfTrace_effect (whole_state h) (forget_state o) (state_normal (whole_state h))
  rw [pure_survival h,← batch_overlap o h] at he
  apply le_trans _ he
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gap_nonneg _ _)
    (gap_le (o.unit i) h) 2) (o.nn i)

end Mregs
