import Mregs.Links

/-! Direct estimates for all six directions of quantum communication. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem sendAB (p : Parameter) {m : Payload A B C} (h : unitVec (atA m))
    (g : unitVec (atB m)) :
    measureE p (wire (atB m) g) ≤ measureE p (wire (atA m) h + pairAB) := by
  obtain ⟨hs,he⟩ := supplyAB h
  rw [← he]
  choose hu hv using fun j => restoreB (correct_unit (A := B) j).1 (correct_unit j).2 p g
  exact four_way p (.first _ read_complete hs hu (transferAB m)) hv

theorem sendBA (p : Parameter) {m : Payload A B C} (h : unitVec (atB m))
    (g : unitVec (atA m)) :
    measureE p (wire (atA m) g) ≤ measureE p (wire (atB m) h + pairAB) := by
  obtain ⟨hs,he⟩ := supplyAB h
  rw [← he]
  choose hu hv using fun j => restoreA (correct_unit (A := A) j).1 (correct_unit j).2 p g
  exact four_way p (.second _ read_complete hs hu (transferBA m)) hv

theorem sendAC (p : Parameter) {m : Payload A B C} (h : unitVec (atA m))
    (g : unitVec (atC m)) :
    measureE p (wire (atC m) g) ≤ measureE p (wire (atA m) h + pairAC) := by
  obtain ⟨hs,he⟩ := supplyAC h
  rw [← he]
  choose hu hv using fun j => restoreC (correct_unit (A := C) j).1 (correct_unit j).2 p g
  exact four_way p (.first _ read_complete hs hu (transferAC m)) hv

theorem sendCA (p : Parameter) {m : Payload A B C} (h : unitVec (atC m))
    (g : unitVec (atA m)) :
    measureE p (wire (atA m) g) ≤ measureE p (wire (atC m) h + pairAC) := by
  obtain ⟨hs,he⟩ := supplyAC h
  rw [← he]
  choose hu hv using fun j => restoreA (correct_unit (A := A) j).1 (correct_unit j).2 p g
  exact four_way p (.third _ read_complete hs hu (transferCA m)) hv

theorem sendBC (p : Parameter) {m : Payload A B C} (h : unitVec (atB m))
    (g : unitVec (atC m)) :
    measureE p (wire (atC m) g) ≤ measureE p (wire (atB m) h + pairBC) := by
  obtain ⟨hs,he⟩ := supplyBC h
  rw [← he]
  choose hu hv using fun j => restoreC (correct_unit (A := C) j).1 (correct_unit j).2 p g
  exact four_way p (.second _ read_complete hs hu (transferBC m)) hv

theorem sendCB (p : Parameter) {m : Payload A B C} (h : unitVec (atC m))
    (g : unitVec (atB m)) :
    measureE p (wire (atB m) g) ≤ measureE p (wire (atC m) h + pairBC) := by
  obtain ⟨hs,he⟩ := supplyBC h
  rw [← he]
  choose hu hv using fun j => restoreB (correct_unit (A := B) j).1 (correct_unit j).2 p g
  exact four_way p (.third _ read_complete hs hu (transferCB m)) hv

def threeLinks := pairAB + pairAC + pairBC

inductive Send : Register → Register → Prop where
  | fromAtoB {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      (m : Payload A B C) (h : unitVec (atA m)) (g : unitVec (atB m)) :
      Send (wire (atA m) h) (wire (atB m) g)
  | fromBtoA {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      (m : Payload A B C) (h : unitVec (atB m)) (g : unitVec (atA m)) :
      Send (wire (atB m) h) (wire (atA m) g)
  | fromAtoC {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      (m : Payload A B C) (h : unitVec (atA m)) (g : unitVec (atC m)) :
      Send (wire (atA m) h) (wire (atC m) g)
  | fromCtoA {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      (m : Payload A B C) (h : unitVec (atC m)) (g : unitVec (atA m)) :
      Send (wire (atC m) h) (wire (atA m) g)
  | fromBtoC {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      (m : Payload A B C) (h : unitVec (atB m)) (g : unitVec (atC m)) :
      Send (wire (atB m) h) (wire (atC m) g)
  | fromCtoB {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C]
      (m : Payload A B C) (h : unitVec (atC m)) (g : unitVec (atB m)) :
      Send (wire (atC m) h) (wire (atB m) g)

theorem send_bound (p : Parameter) {x y : Register} (h : Send x y) :
    measureE p y ≤ measureE p x + measureE p threeLinks := by
  rw [threeLinks,map_add,map_add]
  have ha := (measure_bounds p pairAB).1
  have hb := (measure_bounds p pairAC).1
  have hc := (measure_bounds p pairBC).1
  cases h with
  | fromAtoB m h g =>
    apply (sendAB p h g).trans
    rw [map_add]
    linarith only [ha,hb,hc]
  | fromBtoA m h g =>
    apply (sendBA p h g).trans
    rw [map_add]
    linarith only [ha,hb,hc]
  | fromAtoC m h g =>
    apply (sendAC p h g).trans
    rw [map_add]
    linarith only [ha,hb,hc]
  | fromCtoA m h g =>
    apply (sendCA p h g).trans
    rw [map_add]
    linarith only [ha,hb,hc]
  | fromBtoC m h g =>
    apply (sendBC p h g).trans
    rw [map_add]
    linarith only [ha,hb,hc]
  | fromCtoB m h g =>
    apply (sendCB p h g).trans
    rw [map_add]
    linarith only [ha,hb,hc]

end Mregs
