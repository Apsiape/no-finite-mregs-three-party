import Mregs.Teleport

/-! The three actual Bell resources and register conventions for a moving qubit. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def abVec : Triple Bool Bool Unit := .of fun i _ => if i.1=i.2 then halfRoot else 0
def acVec : Triple Bool Unit Bool := .of fun i j => if i.1=j then halfRoot else 0
def bcVec : Triple Unit Bool Bool := .of fun i j => if i.2=j then halfRoot else 0

theorem abUnit : unitVec abVec := by
  norm_num [unitVec,reduced,trace,diag_apply,mul_apply,conjTranspose_apply,abVec,
    Fintype.sum_prod_type,halfRoot_real,halfRoot_sq]

theorem acUnit : unitVec acVec := by
  norm_num [unitVec,reduced,trace,diag_apply,mul_apply,conjTranspose_apply,acVec,
    Fintype.sum_prod_type,halfRoot_real,halfRoot_sq]

theorem bcUnit : unitVec bcVec := by
  norm_num [unitVec,reduced,trace,diag_apply,mul_apply,conjTranspose_apply,bcVec,
    Fintype.sum_prod_type,halfRoot_real,halfRoot_sq]

def pairAB := wire abVec abUnit
def pairAC := wire acVec acUnit
def pairBC := wire bcVec bcUnit

def attachAB (ψ : Triple A B C) : Triple (A × Bool) (B × Bool) C :=
  .of fun i j => ψ (i.1.1,i.2.1) j * (if i.1.2=i.2.2 then halfRoot else 0)

def attachAC (ψ : Triple A B C) : Triple (A × Bool) B (C × Bool) :=
  .of fun i j => ψ (i.1.1,i.2) j.1 * (if i.1.2=j.2 then halfRoot else 0)

def attachBC (ψ : Triple A B C) : Triple A (B × Bool) (C × Bool) :=
  .of fun i j => ψ (i.1,i.2.1) j.1 * (if i.2.2=j.2 then halfRoot else 0)

variable {ψ : Triple A B C}

theorem supplyAB (h : unitVec ψ) :
    ∃ g : unitVec (attachAB ψ), wire (attachAB ψ) g = wire ψ h + pairAB := by
  have hg : unitVec (attachAB ψ) := by
    simpa only [unitVec,reduced,trace,diag_apply,mul_apply,conjTranspose_apply,productVec,of_apply,
      attachAB,abVec,Fintype.sum_prod_type,Fintype.sum_unique] using unit_product h abUnit
  refine ⟨hg,?_⟩
  apply reg_sound (x := pack _ hg) (y := productInput (pack _ h) (pack _ abUnit))
  exact ⟨Equiv.refl _,Equiv.refl _,(Equiv.prodPUnit _).symm,fun _ _ _ => rfl⟩

theorem supplyAC (h : unitVec ψ) :
    ∃ g : unitVec (attachAC ψ), wire (attachAC ψ) g = wire ψ h + pairAC := by
  have hg : unitVec (attachAC ψ) := by
    simpa only [unitVec,reduced,trace,diag_apply,mul_apply,conjTranspose_apply,productVec,of_apply,
      attachAC,acVec,Fintype.sum_prod_type,Fintype.sum_unique] using unit_product h acUnit
  refine ⟨hg,?_⟩
  apply reg_sound (x := pack _ hg) (y := productInput (pack _ h) (pack _ acUnit))
  exact ⟨Equiv.refl _,(Equiv.prodPUnit _).symm,Equiv.refl _,fun _ _ _ => rfl⟩

theorem supplyBC (h : unitVec ψ) :
    ∃ g : unitVec (attachBC ψ), wire (attachBC ψ) g = wire ψ h + pairBC := by
  have hg : unitVec (attachBC ψ) := by
    simpa only [unitVec,reduced,trace,diag_apply,mul_apply,conjTranspose_apply,productVec,of_apply,
      attachBC,bcVec,Fintype.sum_prod_type,Fintype.sum_unique] using unit_product h bcUnit
  refine ⟨hg,?_⟩
  apply reg_sound (x := pack _ hg) (y := productInput (pack _ h) (pack _ bcUnit))
  exact ⟨(Equiv.prodPUnit _).symm,Equiv.refl _,Equiv.refl _,fun _ _ _ => rfl⟩

abbrev Payload (A B C : Type) := A → B → C → Bool → ℂ

def atA (m : Payload A B C) : Triple (A × Bool) B C := .of fun i j => m i.1.1 i.2 j i.1.2
def atB (m : Payload A B C) : Triple A (B × Bool) C := .of fun i j => m i.1 i.2.1 j i.2.2
def atC (m : Payload A B C) : Triple A B (C × Bool) := .of fun i j => m i.1 i.2 j.1 j.2

omit [Fintype C] [DecidableEq C] in
theorem transferAB (m : Payload A B C) (j : Outcomes) :
    leftAct (bellRead A j) * attachAB (atA m) =
      √quarter • (rightAct (correct B j) * atB m) := by
  ext ⟨a,b,r⟩ c
  cases r <;> simp [leftAct,rightAct,correct,tens,Matrix.one_apply,Matrix.smul_apply,Complex.real_smul,
    quarter_root,bellRead,bra,attachAB,atA,atB,mul_apply,Fintype.sum_prod_type] <;>
  ring


omit [Fintype C] [DecidableEq C] in
theorem transferBA (m : Payload A B C) (j : Outcomes) :
    rightAct (bellRead B j) * attachAB (atB m) =
      √quarter • (leftAct (correct A j) * atA m) := by
  ext ⟨⟨a,r⟩,b⟩ c
  cases r <;> simp [leftAct,rightAct,correct,tens,Matrix.one_apply,Matrix.smul_apply,Complex.real_smul,
    quarter_root,bellRead,bra,attachAB,atB,atA,mul_apply,Fintype.sum_prod_type] <;>
    ring

theorem transferAC (m : Payload A B C) (j : Outcomes) :
    leftAct (bellRead A j) * attachAC (atA m) =
      √quarter • (atC m * (correct C j)ᴴ) := by
  ext ⟨a,b⟩ ⟨c,r⟩
  cases r <;> simp [leftAct,rightAct,correct,tens,Matrix.one_apply,Matrix.smul_apply,Complex.real_smul,
    quarter_root,bellRead,bra,attachAC,atA,atC,mul_apply,Fintype.sum_prod_type,
    conjTranspose_apply,apply_ite (starRingEnd ℂ),pauli_real] <;>
    ring

theorem transferCA (m : Payload A B C) (j : Outcomes) :
    attachAC (atC m) * (bellRead C j)ᴴ =
      √quarter • (leftAct (correct A j) * atA m) := by
  ext ⟨⟨a,r⟩,b⟩ c
  cases r <;> simp [leftAct,rightAct,correct,tens,Matrix.one_apply,Matrix.smul_apply,Complex.real_smul,
    quarter_root,bellRead,bra,attachAC,atC,atA,mul_apply,Fintype.sum_prod_type,
    conjTranspose_apply,apply_ite (starRingEnd ℂ),pauli_real,halfRoot_real] <;>
    ring

theorem transferBC (m : Payload A B C) (j : Outcomes) :
    rightAct (bellRead B j) * attachBC (atB m) =
      √quarter • (atC m * (correct C j)ᴴ) := by
  ext ⟨a,b⟩ ⟨c,r⟩
  cases r <;> simp [rightAct,correct,tens,Matrix.one_apply,Matrix.smul_apply,Complex.real_smul,
    quarter_root,bellRead,bra,attachBC,atB,atC,mul_apply,Fintype.sum_prod_type,
    conjTranspose_apply,apply_ite (starRingEnd ℂ),pauli_real] <;>
    ring

theorem transferCB (m : Payload A B C) (j : Outcomes) :
    attachBC (atC m) * (bellRead C j)ᴴ =
      √quarter • (rightAct (correct B j) * atB m) := by
  ext ⟨a,b,r⟩ c
  cases r <;> simp [rightAct,correct,tens,Matrix.one_apply,Matrix.smul_apply,Complex.real_smul,
    quarter_root,bellRead,bra,attachBC,atC,atB,mul_apply,Fintype.sum_prod_type,
    conjTranspose_apply,apply_ite (starRingEnd ℂ),pauli_real,halfRoot_real] <;>
    ring

end Mregs
