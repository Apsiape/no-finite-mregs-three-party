import Mregs.Local
import Mregs.Boxes
import Mregs.Independence

/-! Arbitrary finite pure triples modulo permutations of local coordinates.
This small equivalence relation suffices to make regrouped products into a
commutative monoid. Unitary invariance will follow from instruments. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

structure Input where
  A : Type
  B : Type
  C : Type
  [fa : Fintype A]
  [fb : Fintype B]
  [fc : Fintype C]
  [da : DecidableEq A]
  [db : DecidableEq B]
  [dc : DecidableEq C]
  ψ : Triple A B C
  unit : unitVec ψ

attribute [instance] Input.fa Input.fb Input.fc Input.da Input.db Input.dc

variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
  [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq E] [DecidableEq F]

def pack (ψ : Triple A B C) (h : unitVec ψ) : Input := ⟨A,B,C,ψ,h⟩

def rename (x y : Input) := ∃ (f : x.A ≃ y.A) (g : x.B ≃ y.B) (h : x.C ≃ y.C),
  ∀ a b c, x.ψ (a,b) c = y.ψ (f a,g b) (h c)

theorem rename_refl (x : Input) : rename x x :=
  ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,fun _ _ _ => rfl⟩

theorem rename_symm {x y : Input} (h : rename x y) : rename y x := by
  obtain ⟨e,f,g,h⟩ := h
  refine ⟨e.symm,f.symm,g.symm,fun a b c => ?_⟩
  rw [h,e.apply_symm_apply,f.apply_symm_apply,g.apply_symm_apply]

theorem rename_trans {x y z : Input} (h : rename x y) (g : rename y z) : rename x z := by
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨d,e,f,g⟩ := g
  exact ⟨a.trans d,b.trans e,c.trans f,fun i j k => (h i j k).trans (g _ _ _)⟩

def formats : Setoid Input := ⟨rename,rename_refl,rename_symm,rename_trans⟩
def Register := Quotient formats
def reg (x : Input) : Register := Quotient.mk formats x
def productInput (x y : Input) := pack (productVec x.ψ y.ψ) (unit_product x.unit y.unit)

theorem rename_product {x y u v : Input} (h : rename x u) (g : rename y v) :
    rename (productInput x y) (productInput u v) := by
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨d,e,f,g⟩ := g
  refine ⟨a.prodCongr d,b.prodCongr e,c.prodCongr f,?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ ⟨r,s⟩
  exact congrArg₂ (· * ·) (h i k r) (g j l s)

def emptyInput : Input := pack (A := Unit) (B := Unit) (C := Unit) (.of fun _ _ => 1)
  (by simp [unitVec,reduced,trace,diag_apply,mul_apply])

instance regAdd : Add Register :=
  ⟨Quotient.lift₂ (fun x y => reg (productInput x y))
    (fun _ _ _ _ h g => Quotient.sound (rename_product h g))⟩

instance regZero : Zero Register := ⟨reg emptyInput⟩

theorem reg_add (x y : Input) : reg x + reg y = reg (productInput x y) := rfl

theorem reg_sound {x y : Input} (h : rename x y) : reg x = reg y := Quotient.sound h

theorem reg_zero_add (x : Register) : 0 + x = x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    apply reg_sound (x := productInput emptyInput x)
    refine ⟨Equiv.punitProd _,Equiv.punitProd _,Equiv.punitProd _,fun i j k => ?_⟩
    exact one_mul _

theorem reg_comm (x y : Register) : x+y = y+x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      apply reg_sound (x := productInput x y) (y := productInput y x)
      exact ⟨Equiv.prodComm _ _,Equiv.prodComm _ _,Equiv.prodComm _ _,fun _ _ _ => mul_comm _ _⟩

theorem reg_assoc (x y z : Register) : (x+y)+z = x+(y+z) := by
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      induction z using Quotient.inductionOn with
      | _ z =>
        apply reg_sound (x := productInput (productInput x y) z) (y := productInput x (productInput y z))
        exact ⟨Equiv.prodAssoc _ _ _,Equiv.prodAssoc _ _ _,Equiv.prodAssoc _ _ _,
          fun _ _ _ => mul_assoc _ _ _⟩

instance regMonoid : AddCommMonoid Register where
  add_assoc := reg_assoc
  zero_add := reg_zero_add
  add_zero x := (reg_comm x 0).trans (reg_zero_add x)
  add_comm := reg_comm
  nsmul := nsmulRec

def logSize (x : Input) := bits (Fintype.card (x.A × x.B))
def width : Register →+ ℝ where
  toFun := Quotient.lift logSize (by
    intro x y h
    obtain ⟨a,b,c,_⟩ := h
    unfold logSize
    rw [Fintype.card_congr (a.prodCongr b)])
  map_zero' := by
    change bits (Fintype.card (Unit × Unit)) = 0
    simp [bits]
  map_add' x y := by
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        change bits (Fintype.card ((x.A × y.A) × (x.B × y.B))) = logSize x + logSize y
        rw [Fintype.card_congr (Equiv.prodProdProdComm _ _ _ _),Fintype.card_prod,Nat.cast_mul,
          logSize,logSize,bits,bits,bits,Real.log_mul (size_pos (pure_state x.unit)).ne'
            (size_pos (pure_state y.unit)).ne',add_div]

theorem width_nonneg (x : Register) : 0 ≤ width x := by
  induction x using Quotient.inductionOn with
  | _ x => exact size_nonneg (pure_state x.unit)

end Mregs
