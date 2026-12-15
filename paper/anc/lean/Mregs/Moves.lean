import Mregs.Reindex

/-! A finite local move consists of a complete family of Kraus matrices
and normalized conditional vectors. Kraus refinements may retain every
outcome, including outcomes with probability zero. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

def wire {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (ψ : Triple A B C) (h : unitVec ψ) :=
  reg (pack ψ h)

variable {I : Type} [Fintype I]

inductive LocalMove (w : I → ℝ) : Register → (I → Register) → Prop where
  | first {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {ψ : Triple A B C} {φ : I → Triple D B C} (V : I → Matrix D A ℂ) (hV : Complete V)
      (h : unitVec ψ) (g : ∀ i, unitVec (φ i))
      (he : ∀ i, leftAct (V i) * ψ = √(w i) • φ i) :
      LocalMove w (wire ψ h) (fun i => wire (φ i) (g i))
  | second {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {ψ : Triple A B C} {φ : I → Triple A D C} (V : I → Matrix D B ℂ) (hV : Complete V)
      (h : unitVec ψ) (g : ∀ i, unitVec (φ i))
      (he : ∀ i, rightAct (V i) * ψ = √(w i) • φ i) :
      LocalMove w (wire ψ h) (fun i => wire (φ i) (g i))
  | third {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {ψ : Triple A B C} {φ : I → Triple A B D} (V : I → Matrix D C ℂ) (hV : Complete V)
      (h : unitVec ψ) (g : ∀ i, unitVec (φ i))
      (he : ∀ i, ψ * (V i)ᴴ = √(w i) • φ i) :
      LocalMove w (wire ψ h) (fun i => wire (φ i) (g i))

variable {w : I → ℝ} {x : Register} {u : I → Register}

theorem move_tensor (h : LocalMove w x u) (y : Register) :
    LocalMove w (x+y) (fun i => u i + y) := by
  induction y using Quotient.inductionOn with
  | _ y =>
    cases h with
    | first V hV h g he =>
      exact .first _ (left_complete y.A hV) (unit_product h y.unit)
        (fun i => unit_product (g i) y.unit) (fun i => by rw [prod_left,he,prod_scale])
    | second V hV h g he =>
      exact .second _ (left_complete y.B hV) (unit_product h y.unit)
        (fun i => unit_product (g i) y.unit) (fun i => by rw [prod_right,he,prod_scale])
    | third V hV h g he =>
      exact .third _ (left_complete y.C hV) (unit_product h y.unit)
        (fun i => unit_product (g i) y.unit) (fun i => by rw [prod_last,he,prod_scale])

theorem move_cost (p : Parameter) (hw : ∀ i, 0 ≤ w i) (h : LocalMove w x u) :
    ∑ i, w i * resourceCost p (u i) ≤ resourceCost p x := by
  classical
  cases h with
  | first V hV h g he => exact moveA (closed_parameter p) hV h g hw he
  | second V hV h g he => exact moveB (closed_parameter p) hV h g hw he
  | third V hV h g he => exact moveC (closed_parameter p) hV h g hw he

theorem move_measure (p : Parameter) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (h : LocalMove w x u) : ∑ i, w i * measureE p (u i) ≤ measureE p x := by
  apply mean_average (resource_bound p)
  intro y
  simp only [difference,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ht,one_mul]
  exact sub_le_sub (move_cost p hw (move_tensor h y)) le_rfl

/-- Finite trees with unrestricted classical conditioning. Equality of the
terminal ensembles is expressed by integration against every real function,
so regrouping or forgetting a classical label is immaterial. -/
def average (o : Ensemble Register) (v : Register → ℝ) := ∑ i, o.w i * v (o.state i)

inductive FiniteLOCC : Register → Ensemble Register → Prop where
  | stop (x : Register) (o : Ensemble Register) (h : ∀ v, average o v = v x) : FiniteLOCC x o
  | step {J : Type} [Fintype J] {w : J → ℝ} {x : Register} {u : J → Register}
      (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) (hm : LocalMove w x u)
      (l : J → Ensemble Register) (sub : ∀ j, FiniteLOCC (u j) (l j))
      (o : Ensemble Register) (h : ∀ v, average o v = ∑ j, w j * average (l j) v) :
      FiniteLOCC x o

theorem locc_measure (p : Parameter) {o : Ensemble Register} (h : FiniteLOCC x o) :
    average o (measureE p) ≤ measureE p x := by
  induction h with
  | stop _ _ h => exact (h _).le
  | step hw ht hm l _ o h ih =>
    rw [h]
    exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hw j)).trans
      (move_measure p hw ht hm)

end Mregs
