import Mregs.Refine

/-! An operational description before refinement. Each node may use a
completely positive instrument with arbitrary classical outcomes and
apply a different continuation after every result. Processors take
unnormalized density operators to the final labelled blocks. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

variable {X Y Z G : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq G]
  {x : Register} {q : ℕ}

inductive Circuit {G X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    [DecidableEq Y] [DecidableEq Z] [DecidableEq G] :
    {A B C : Type} → [Fintype A] → [Fintype B] → [Fintype C] →
    [DecidableEq A] → [DecidableEq B] → [DecidableEq C] →
    ℕ → Processor A B C G X Y Z → Prop where
  | done {q : ℕ} {N : Processor X Y Z G X Y Z} (g : G) (h : ∀ T, N T = mark g T) : Circuit q N
  | applyA {A B C D J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {q : ℕ} {N : Processor A B C G X Y Z} (Φ : J → Channel A D) (h : Operation Φ)
      (L : J → Processor D B C G X Y Z) (sub : ∀ j, Circuit q (L j))
      (he : ∀ T, N T = ∑ j, L j (onA (Φ j) T)) : Circuit q N
  | applyB {A B C D J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {q : ℕ} {N : Processor A B C G X Y Z} (Φ : J → Channel B D) (h : Operation Φ)
      (L : J → Processor A D C G X Y Z) (sub : ∀ j, Circuit q (L j))
      (he : ∀ T, N T = ∑ j, L j (onB (Φ j) T)) : Circuit q N
  | applyC {A B C D J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {q : ℕ} {N : Processor A B C G X Y Z} (Φ : J → Channel C D) (h : Operation Φ)
      (L : J → Processor A B D G X Y Z) (sub : ∀ j, Circuit q (L j))
      (he : ∀ T, N T = ∑ j, L j (onC (Φ j) T)) : Circuit q N
  | routeAB {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      {q : ℕ} {N : Processor (A × Bool) B C G X Y Z}
      (L : Processor A (B × Bool) C G X Y Z) (sub : Circuit q L)
      (he : ∀ m : Payload A B C, N (ket (atA m)) = L (ket (atB m))) : Circuit (q+1) N
  | routeBA {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      {q : ℕ} {N : Processor A (B × Bool) C G X Y Z}
      (L : Processor (A × Bool) B C G X Y Z) (sub : Circuit q L)
      (he : ∀ m : Payload A B C, N (ket (atB m)) = L (ket (atA m))) : Circuit (q+1) N
  | routeAC {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      {q : ℕ} {N : Processor (A × Bool) B C G X Y Z}
      (L : Processor A B (C × Bool) G X Y Z) (sub : Circuit q L)
      (he : ∀ m : Payload A B C, N (ket (atA m)) = L (ket (atC m))) : Circuit (q+1) N
  | routeCA {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      {q : ℕ} {N : Processor A B (C × Bool) G X Y Z}
      (L : Processor (A × Bool) B C G X Y Z) (sub : Circuit q L)
      (he : ∀ m : Payload A B C, N (ket (atC m)) = L (ket (atA m))) : Circuit (q+1) N
  | routeBC {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      {q : ℕ} {N : Processor A (B × Bool) C G X Y Z}
      (L : Processor A B (C × Bool) G X Y Z) (sub : Circuit q L)
      (he : ∀ m : Payload A B C, N (ket (atB m)) = L (ket (atC m))) : Circuit (q+1) N
  | routeCB {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      {q : ℕ} {N : Processor A B (C × Bool) G X Y Z}
      (L : Processor A (B × Bool) C G X Y Z) (sub : Circuit q L)
      (he : ∀ m : Payload A B C, N (ket (atC m)) = L (ket (atB m))) : Circuit (q+1) N

theorem refine_circuit {N : Processor A B C G X Y Z} (hc : Circuit q N) :
    ∀ (ψ : Triple A B C) (h : unitVec ψ), Realized q (wire ψ h) (N (ket ψ)) := by
  induction hc with
  | done g he =>
    intro ψ h
    rw [he]
    exact realize_stop _ _ h
  | applyA Φ hΦ L _ he ih =>
    intro ψ h
    rw [he]
    exact realizeA h hΦ L ih
  | applyB Φ hΦ L _ he ih =>
    intro ψ h
    rw [he]
    exact realizeB h hΦ L ih
  | applyC Φ hΦ L _ he ih =>
    intro ψ h
    rw [he]
    exact realizeC h hΦ L ih
  | routeAB L _ he ih =>
    intro ψ h
    let m := fun a b c t => ψ ((a,t),b) c
    have hs : unitVec (atA m) := h
    obtain ⟨h₁,h₂⟩ := weight_ABC m
    have ht : unitVec (atB m) := weight_unit.mpr (h₁.symm.trans (weight_unit.mp hs))
    exact (he m).symm ▸ realize_send (.fromAtoB m hs ht) (ih _ ht)
  | routeBA L _ he ih =>
    intro ψ h
    let m := fun a b c t => ψ (a,(b,t)) c
    have hs : unitVec (atB m) := h
    obtain ⟨h₁,h₂⟩ := weight_ABC m
    have ht : unitVec (atA m) := weight_unit.mpr (h₁.symm.symm.trans (weight_unit.mp hs))
    exact (he m).symm ▸ realize_send (.fromBtoA m hs ht) (ih _ ht)
  | routeAC L _ he ih =>
    intro ψ h
    let m := fun a b c t => ψ ((a,t),b) c
    have hs : unitVec (atA m) := h
    obtain ⟨h₁,h₂⟩ := weight_ABC m
    have ht : unitVec (atC m) := weight_unit.mpr ((h₁.trans h₂).symm.trans (weight_unit.mp hs))
    exact (he m).symm ▸ realize_send (.fromAtoC m hs ht) (ih _ ht)
  | routeCA L _ he ih =>
    intro ψ h
    let m := fun a b c t => ψ (a,b) (c,t)
    have hs : unitVec (atC m) := h
    obtain ⟨h₁,h₂⟩ := weight_ABC m
    have ht : unitVec (atA m) := weight_unit.mpr ((h₂.symm.trans h₁.symm).symm.trans (weight_unit.mp hs))
    exact (he m).symm ▸ realize_send (.fromCtoA m hs ht) (ih _ ht)
  | routeBC L _ he ih =>
    intro ψ h
    let m := fun a b c t => ψ (a,(b,t)) c
    have hs : unitVec (atB m) := h
    obtain ⟨h₁,h₂⟩ := weight_ABC m
    have ht : unitVec (atC m) := weight_unit.mpr (h₂.symm.trans (weight_unit.mp hs))
    exact (he m).symm ▸ realize_send (.fromBtoC m hs ht) (ih _ ht)
  | routeCB L _ he ih =>
    intro ψ h
    let m := fun a b c t => ψ (a,b) (c,t)
    have hs : unitVec (atC m) := h
    obtain ⟨h₁,h₂⟩ := weight_ABC m
    have ht : unitVec (atB m) := weight_unit.mpr (h₂.symm.symm.trans (weight_unit.mp hs))
    exact (he m).symm ▸ realize_send (.fromCtoB m hs ht) (ih _ ht)

end Mregs
