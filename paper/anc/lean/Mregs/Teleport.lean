import Mregs.Measures

/-! The four Bell measurement operators and conditional Pauli corrections
for one qubit. The local spectator index can have any finite dimension. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

abbrev Outcomes := Bool × Bool

def pauli (j : Outcomes) : Matrix Bool Bool ℂ :=
  .of fun r t => if r = (t ^^ j.1) then (if t && j.2 then -1 else 1) else 0

def bra (j : Outcomes) (t r : Bool) := halfRoot * pauli j r t

def bellRead (A : Type) [DecidableEq A] (j : Outcomes) : Matrix A ((A × Bool) × Bool) ℂ :=
  .of fun i k => if i=k.1.1 then bra j k.1.2 k.2 else 0

def correct (A : Type) [DecidableEq A] (j : Outcomes) := rightAct (A := A) (pauli j)

def quarter : ℝ := ((1:ℝ)/(1+1))^2

theorem quarter_pos : 0 ≤ quarter := sq_nonneg _

theorem quarters : ∑ _j : Outcomes, quarter = 1 := by norm_num [quarter,Outcomes]

theorem quarter_root : ((√quarter : ℝ) : ℂ) = halfRoot * halfRoot := by
  rw [quarter,Real.sqrt_sq (by positivity),halfRoot_sq]
  push_cast
  rfl

theorem pauli_real (j : Outcomes) (x y : Bool) : (starRingEnd ℂ) (pauli j x y) = pauli j x y := by
  simp [pauli,apply_ite (starRingEnd ℂ)]

theorem bra_real (j : Outcomes) (x y : Bool) : (starRingEnd ℂ) (bra j x y) = bra j x y := by
  rw [bra,map_mul,halfRoot_real,pauli_real]

theorem pauli_unit (j : Outcomes) : (pauli j)ᴴ * pauli j = 1 ∧ pauli j * (pauli j)ᴴ = 1 := by
  rcases j with ⟨x,y⟩
  constructor <;> ext i k <;> cases x <;> cases y <;> cases i <;> cases k <;>
    norm_num [pauli,mul_apply,conjTranspose_apply,Matrix.one_apply]

theorem bra_total (a b c d : Bool) :
    ∑ j, (starRingEnd ℂ) (bra j a b) * bra j c d =
      if (a,b) = (c,d) then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Fintype.sum_prod_type,bra_real,bra,pauli,halfRoot_real,halfRoot_sq]

theorem read_complete : Complete (bellRead A) := by
  unfold Complete
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩
  rw [Matrix.sum_apply,Matrix.one_apply]
  by_cases ha : a = x
  · subst x
    simpa [bellRead,mul_apply,conjTranspose_apply,apply_ite (starRingEnd ℂ)]
      using bra_total b c y z
  · simp [bellRead,mul_apply,conjTranspose_apply,apply_ite (starRingEnd ℂ),ha,Ne.symm ha]

theorem correct_unit (j : Outcomes) :
    (correct A j)ᴴ * correct A j = 1 ∧ correct A j * (correct A j)ᴴ = 1 := by
  simp only [correct,rightAct,tens_star,tens_mul,conjTranspose_one,Matrix.one_mul,
    (pauli_unit j).1,(pauli_unit j).2,tens_id,and_self]

theorem deterministic {x y : Register} (p : Parameter)
    (h : LocalMove (fun _ : Unit => 1) x (fun _ => y)) : measureE p y ≤ measureE p x := by
  simpa using move_measure p (fun _ => zero_le_one) (by simp) h

theorem four_way (p : Parameter) {x y : Register} {u : Outcomes → Register}
    (h : LocalMove (fun _ => quarter) x u) (g : ∀ j, measureE p y ≤ measureE p (u j)) :
    measureE p y ≤ measureE p x := by
  apply le_trans _ (move_measure p (fun _ => quarter_pos) quarters h)
  have he := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (g j) quarter_pos
  rwa [← Finset.sum_mul,quarters,one_mul] at he


omit [Fintype A] [DecidableEq B] in
theorem single_complete {K : Matrix B A ℂ} (hK : Kᴴ * K = 1) :
    Complete (fun _ : Unit => K) := by simpa [Complete] using hK

theorem restoreA {V : Matrix A A ℂ} (h : Vᴴ * V = 1) (g : V * Vᴴ = 1) (p : Parameter)
    {ψ : Triple A B C} (hψ : unitVec ψ) :
    ∃ ht : unitVec (leftAct V * ψ),
      measureE p (wire ψ hψ) ≤ measureE p (wire (leftAct V * ψ) ht) := by
  have hh := unit_after (left_complete B (single_complete h)) hψ
  refine ⟨hh,deterministic p (.first (fun _ => Vᴴ) (single_complete ?_) hh
    (fun _ => hψ) (fun _ => ?_))⟩
  · rwa [conjTranspose_conjTranspose]
  · rw [← Matrix.mul_assoc,leftAct,leftAct,tens_mul,h,Matrix.one_mul,tens_id,Matrix.one_mul,
      Real.sqrt_one,one_smul]

theorem restoreB {V : Matrix B B ℂ} (h : Vᴴ * V = 1) (g : V * Vᴴ = 1) (p : Parameter)
    {ψ : Triple A B C} (hψ : unitVec ψ) :
    ∃ ht : unitVec (rightAct V * ψ),
      measureE p (wire ψ hψ) ≤ measureE p (wire (rightAct V * ψ) ht) := by
  have hh := unit_after (right_complete A (single_complete h)) hψ
  refine ⟨hh,deterministic p (.second (fun _ => Vᴴ) (single_complete ?_) hh
    (fun _ => hψ) (fun _ => ?_))⟩
  · rwa [conjTranspose_conjTranspose]
  · rw [← Matrix.mul_assoc,rightAct,rightAct,tens_mul,h,Matrix.one_mul,tens_id,Matrix.one_mul,
      Real.sqrt_one,one_smul]

theorem restoreC {V : Matrix C C ℂ} (h : Vᴴ * V = 1) (g : V * Vᴴ = 1) (p : Parameter)
    {ψ : Triple A B C} (hψ : unitVec ψ) :
    ∃ ht : unitVec (ψ * Vᴴ),
      measureE p (wire ψ hψ) ≤ measureE p (wire (ψ * Vᴴ) ht) := by
  have hh : unitVec (ψ * Vᴴ) := by
    rw [unitVec,reduced,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc ψ,h,Matrix.mul_one]
    exact hψ
  refine ⟨hh,deterministic p (.third (fun _ => Vᴴ) (single_complete ?_) hh
    (fun _ => hψ) (fun _ => ?_))⟩
  · rwa [conjTranspose_conjTranspose]
  · rw [conjTranspose_conjTranspose,Matrix.mul_assoc,h,Matrix.mul_one,Real.sqrt_one,one_smul]

end Mregs
