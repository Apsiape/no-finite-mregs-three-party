import Mregs.Tensor

/-! Finite decompositions and their infimum. Zero and the two closure operations
encode unused weight, positive rescaling and concatenation. -/
noncomputable section
open Matrix Real
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

abbrev Op (A B : Type) := Matrix (A × B) (A × B) ℂ
def vec {A B : Type} (M : Matrix A B ℂ) (i : A × B) := M i.1 i.2
def ket {A B : Type} (M : Matrix A B ℂ) : Op A B := vecMulVec (vec M) (star (vec M))

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {p a b : ℝ} {T U : Op A B} {S : Op C D}

def grouped (T : Op A B) (S : Op C D) : Op (A × C) (B × D) :=
  .of fun i j => T (i.1.1,i.2.1) (j.1.1,j.2.1) * S (i.1.2,i.2.2) (j.1.2,j.2.2)

inductive Paid (p : ℝ) : Op A B → ℝ → Prop
  | empty : Paid p 0 0
  | pure (M : Matrix A B ℂ) : Paid p (ket M) (sch p M ^ 2)
  | join {T U : Op A B} {a b : ℝ} : Paid p T a → Paid p U b → Paid p (T+U) (a+b)
  | weight {T : Op A B} {a w : ℝ} : 0 ≤ w → Paid p T a → Paid p (w • T) (w*a)

def cost (p : ℝ) (T : Op A B) := sInf {a | Paid p T a}
def Ball (p : ℝ) (T : Op A B) : Prop := T.PosSemidef ∧ cost p T ≤ 1

theorem paid_psd (h : Paid p T a) : T.PosSemidef := by
  induction h with
  | empty => exact .zero
  | pure M => exact posSemidef_vecMulVec_self_star _
  | join _ _ h g => exact h.add g
  | weight hw _ h => exact h.smul hw

theorem paid_nn (h : Paid p T a) : 0 ≤ a := by
  induction h with
  | empty => exact le_rfl
  | pure M => exact sq_nonneg _
  | join _ _ h g => exact add_nonneg h g
  | weight hw _ h => exact mul_nonneg hw h

theorem paid_sum {I : Type} (s : Finset I) (T : I → Op A B) (a : I → ℝ)
    (h : ∀ i ∈ s, Paid p (T i) (a i)) : Paid p (∑ i ∈ s, T i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .empty
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact .join (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem paid_exists (p : ℝ) (h : T.PosSemidef) : ∃ a, Paid p T a := by
  classical
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  let M (j : A × B) : Matrix A B ℂ := .of fun a b => star (R j (a,b))
  have he : T = ∑ j, ket (M j) := by
    rw [hR,star_eq_conjTranspose]
    ext i k
    simp only [Matrix.sum_apply,ket,vec,vecMulVec_apply,Pi.star_apply,M,of_apply,star_star,
      mul_apply,conjTranspose_apply]
  rw [he]
  exact ⟨_,paid_sum Finset.univ _ (fun j => sch p (M j) ^ 2) (fun j _ => .pure _)⟩

theorem cost_le (h : Paid p T a) : cost p T ≤ a :=
  csInf_le (s := {b | Paid p T b}) ⟨0,fun _ hb => paid_nn hb⟩ h

theorem le_cost (h : T.PosSemidef) (ha : ∀ b, Paid p T b → a ≤ b) : a ≤ cost p T :=
  le_csInf (s := {b | Paid p T b}) (paid_exists p h) ha

theorem cost_nn (p : ℝ) (h : T.PosSemidef) : 0 ≤ cost p T :=
  le_cost h fun _ => paid_nn

theorem cost_add (p : ℝ) (h : T.PosSemidef) (g : U.PosSemidef) :
    cost p (T+U) ≤ cost p T + cost p U := by
  apply sub_le_iff_le_add.mp
  apply le_cost h
  intro a ha
  rw [sub_le_iff_le_add,add_comm a,← sub_le_iff_le_add]
  exact le_cost g fun b hb => by linarith only [cost_le (ha.join hb)]

theorem cost_scale_le (p : ℝ) (h : T.PosSemidef) (ha : 0 ≤ a) :
    cost p (a • T) ≤ a * cost p T := by
  rcases ha.eq_or_lt with he|ha
  · rw [← he,zero_smul,zero_mul]; exact cost_le .empty
  rw [mul_comm,← div_le_iff₀ ha]
  apply le_cost h
  intro b hb
  rw [div_le_iff₀ ha,mul_comm]
  exact cost_le (hb.weight ha.le)

theorem cost_scale (p : ℝ) (h : T.PosSemidef) (ha : 0 ≤ a) :
    cost p (a • T) = a * cost p T := by
  apply le_antisymm (cost_scale_le p h ha)
  rcases ha.eq_or_lt with he|ha
  · rw [← he,zero_mul]; exact cost_nn p (h.smul (by simp))
  have hh := cost_scale_le p (h.smul ha.le) (inv_nonneg.mpr ha.le)
  rw [inv_smul_smul₀ ha.ne',inv_mul_eq_div,le_div_iff₀ ha,mul_comm] at hh
  exact hh

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem ket_tens (M : Matrix A B ℂ) (N : Matrix C D ℂ) :
    grouped (ket M) (ket N) = ket (tens M N) := by
  ext i j
  simp only [grouped,ket,tens,of_apply,vec,vecMulVec_apply,Pi.star_apply,star_mul]
  ring

theorem paid_tens (hp : 1 ≤ p) (h : Paid p T a) (g : Paid p S b) :
    Paid p (grouped T S) (a*b) := by
  induction h with
  | empty =>
    rw [show grouped (0 : Op A B) S = 0 by ext; simp [grouped],zero_mul]
    exact .empty
  | @join T U a c ht hu it iu =>
    rw [show grouped (T+U) S = grouped T S + grouped U S from
      (by ext; simp [grouped,add_mul]),add_mul]
    exact .join it iu
  | @weight T a w hw _ ih =>
    rw [show grouped (w • T) S = w • grouped T S by ext; simp [grouped,Complex.real_smul,mul_assoc],
      mul_assoc]
    exact .weight hw ih
  | pure M =>
    induction g with
    | empty =>
      rw [show grouped (ket M) (0 : Op C D) = 0 by ext; simp [grouped],mul_zero]
      exact .empty
    | pure N =>
      rw [ket_tens,← mul_pow,← sch_tensor hp]
      exact .pure _
    | @join R S b c _ _ ir is =>
      rw [show grouped (ket M) (R+S) = grouped (ket M) R + grouped (ket M) S by
        ext; simp [grouped,mul_add],mul_add]
      exact .join ir is
    | @weight R b w hw _ ih =>
      rw [show grouped (ket M) (w • R) = w • grouped (ket M) R by
        ext; simp [grouped,Complex.real_smul,mul_left_comm],mul_left_comm]
      exact .weight hw ih

theorem cost_tens (hp : 1 ≤ p) (h : T.PosSemidef) (g : S.PosSemidef) :
    cost p (grouped T S) ≤ cost p T * cost p S := by
  have step (a : ℝ) (ha : Paid p T a) : cost p (grouped T S) ≤ a * cost p S := by
    rcases (paid_nn ha).eq_or_lt with hz|hz
    · obtain ⟨b,hb⟩ := paid_exists p g
      simpa only [← hz,zero_mul] using cost_le (paid_tens hp ha hb)
    rw [mul_comm,← div_le_iff₀ hz]
    exact le_cost g fun b hb => (div_le_iff₀ hz).mpr (by rw [mul_comm]; exact cost_le (paid_tens hp ha hb))
  rcases (cost_nn p g).eq_or_lt with hz|hz
  · obtain ⟨a,ha⟩ := paid_exists p h
    simpa only [← hz,mul_zero] using step a ha
  rw [← div_le_iff₀ hz]
  exact le_cost h fun a ha => (div_le_iff₀ hz).mpr (step a ha)

end Mregs
