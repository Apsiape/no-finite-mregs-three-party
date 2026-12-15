import Mregs.State

/-! Finite measurements with a nonnegative number attached to each outcome.
An outcome of positive probability must receive a strictly positive number.
Spectral measurements give the usual finite cross-entropy. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {p : ℝ} {ρ : Obs A B}

structure Measurement (A B : Type) [DecidableEq A] [DecidableEq B] where
  I : Type
  [fin : Fintype I]
  E : I → Op A B
  t : I → ℝ
  ps : ∀ i, (E i).PosSemidef
  nn : ∀ i, 0 ≤ t i
  total : ∑ i, E i = 1

attribute [instance] Measurement.fin

def candidate (m : Measurement A B) := ∑ i, m.t i • m.E i
def score (ρ : Obs A B) (m : Measurement A B) := -∑ i, ρ (m.E i) * bits (m.t i)
def covers (ρ : Obs A B) (m : Measurement A B) := ∀ i, m.t i = 0 → ρ (m.E i) = 0
def allowed (p : ℝ) (ρ : Obs A B) (m : Measurement A B) :=
  Ball p (candidate m) ∧ covers ρ m
def scores (p : ℝ) (ρ : Obs A B) := {x : ℝ | ∃ m, allowed p ρ m ∧ score ρ m = x}
def cross (p : ℝ) (ρ : Obs A B) := sInf (scores p ρ)

omit [Fintype A] [Fintype B] in
theorem prob_total (hρ : Normal ρ) (m : Measurement A B) : ∑ i, ρ (m.E i) = 1 := by
  rw [← map_sum,m.total,hρ.unit]

theorem score_nn (hp : p ∈ Ioc (1:ℝ) 2) (hρ : Normal ρ) {m : Measurement A B}
    (h : allowed p ρ m) : 0 ≤ score ρ m := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have he := expect_ball hρ hp h.1
  simp only [candidate,map_sum,map_smul,smul_eq_mul] at he
  have ht (i : m.I) :
      ρ (m.E i) * bits (m.t i) ≤ (m.t i * ρ (m.E i) - ρ (m.E i)) / log 2 := by
    rcases (m.nn i).eq_or_lt with hi|hi
    · rw [h.2 i hi.symm]; simp
    · rw [bits,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hl.le
      linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hi)
        (hρ.pos _ (m.ps i))]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i
  rw [← Finset.sum_div,Finset.sum_sub_distrib,prob_total hρ m] at hs
  exact neg_nonneg.mpr (hs.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hl.le))

theorem scores_inhabited (p : ℝ) (ρ : Obs A B) : (scores p ρ).Nonempty := by
  let c := cost p (1 : Op A B)
  have hc : 0 ≤ c := cost_nn p .one
  let a := 1 / (1 + c)
  have ha : 0 < a := by unfold a; positivity
  let m : Measurement A B := ⟨Unit,fun _ => 1,fun _ => a,fun _ => .one,fun _ => ha.le,by simp⟩
  refine ⟨_,m,⟨?_,fun i h => False.elim (ha.ne' h)⟩,rfl⟩
  have he : candidate m = a • (1 : Op A B) := by simp [candidate,m]
  rw [he]
  refine ⟨PosSemidef.one.smul ha.le,?_⟩
  rw [cost_scale p .one ha.le]
  change (1 / (1 + c)) * c ≤ 1
  field_simp
  linarith

theorem cross_le (hp : p ∈ Ioc (1:ℝ) 2) (hρ : Normal ρ) {m : Measurement A B}
    (h : allowed p ρ m) : cross p ρ ≤ score ρ m := by
  apply csInf_le (s := scores p ρ) _ ⟨m,h,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨n,hn,rfl⟩
  exact score_nn hp hρ hn

theorem le_cross {a : ℝ} (h : ∀ m, allowed p ρ m → a ≤ score ρ m) : a ≤ cross p ρ := by
  apply le_csInf (scores_inhabited p ρ)
  rintro _ ⟨m,hm,rfl⟩
  exact h m hm

theorem cross_nn (hp : p ∈ Ioc (1:ℝ) 2) (hρ : Normal ρ) : 0 ≤ cross p ρ :=
  le_cross fun _ h => score_nn hp hρ h

def spectralTest (U : Un (A × B)) (t : A × B → ℝ) (ht : ∀ i, 0 ≤ t i) : Measurement A B :=
  ⟨A × B,proj U,t,proj_psd U,ht,proj_sum U⟩

end Mregs
