import Mregs.LocalMap
import Mregs.Atoms

/-! A refined realization keeps the actual terminal amplitudes and their
coarse classical labels, and reproduces every unnormalized output block. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

variable {X Y Z G : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq G]
  {x : Register} {q : ℕ}

abbrev Blocks (G X Y Z : Type) := G → Joint X Y Z
abbrev Processor (A B C G X Y Z : Type) := Joint A B C →ₗ[ℝ] Blocks G X Y Z

def mark (g : G) (T : Joint X Y Z) : Blocks G X Y Z := fun k => if g=k then T else 0

def labelled (o : Batch X Y Z) (lab : Fin o.n → G) : Blocks G X Y Z :=
  ∑ i, o.w i • mark (lab i) (ket (o.φ i))

def Realized (q : ℕ) (x : Register) (M : Blocks G X Y Z) : Prop :=
  ∃ (o : Batch X Y Z) (lab : Fin o.n → G), Network q x (outputList o) ∧ M = labelled o lab

theorem realize_stop (q : ℕ) (g : G) {ψ : Triple X Y Z} (h : unitVec ψ) :
    Realized q (wire ψ h) (mark g (ket ψ)) := by
  let o : Batch X Y Z := ⟨1,fun _ => 1,fun _ => zero_le_one,by simp,fun _ => ψ,fun _ => h⟩
  refine ⟨o,fun _ => g,.classicalPart q (.stop _ _ ?_),?_⟩
  · intro v; change (∑ _ : Fin 1, (1:ℝ) * v (wire ψ h)) = _; simp
  · simp [labelled,o]

theorem realize_send {y : Register} {M : Blocks G X Y Z} (h : Send x y) (hm : Realized q y M) :
    Realized (q+1) x M := by
  obtain ⟨o,l,hg,he⟩ := hm
  exact ⟨o,l,.send h hg,he⟩

theorem realize_mix {u : I → Register} {w : I → ℝ} {M : I → Blocks G X Y Z}
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (h : LocalMove w x u)
    (ho : ∀ i, Realized q (u i) (M i)) : Realized q x (∑ i, w i • M i) := by
  classical
  choose o lab hl he using ho
  let U := Σ i, Fin (o i).n
  let N := Fintype.card U
  let e : Fin N ≃ U := (Fintype.equivFin U).symm
  let v : U → ℝ := fun a => w a.1 * (o a.1).w a.2
  have hv : ∑ a, v a = 1 := by
    unfold U v
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum,Batch.total,mul_one,ht]
  let b : Batch X Y Z := ⟨N,fun j => v (e j),
    fun j => mul_nonneg (hw _) ((o _).nn _),(e.sum_comp v).trans hv,
    fun j => (o (e j).1).φ (e j).2,fun j => (o _).unit _⟩
  refine ⟨b,fun j => lab (e j).1 (e j).2,.step hw ht h (fun i => outputList (o i)) hl _ ?_,?_⟩
  · intro f
    let r : U → ℝ := fun a => v a * f ((outputList (o a.1)).state a.2)
    apply (e.sum_comp r).trans
    unfold r U
    rw [Fintype.sum_sigma]
    simp only [v,mul_assoc,average,outputList,Finset.mul_sum]
    rfl
  · let r : U → Blocks G X Y Z := fun a => v a • mark (lab a.1 a.2) (ket ((o a.1).φ a.2))
    symm
    apply (e.sum_comp r).trans
    unfold r U
    rw [Fintype.sum_sigma]
    simp only [v,he,labelled,mul_smul,Finset.smul_sum]

theorem realize_fork (x : Register) (q : ℕ) (T : J → Joint A B C) (V : J × I → Triple A B C)
    (hs : (∑ j, (T j).trace).re = 1)
    (hr : ∀ j, T j = ∑ i, ket (V (j,i)))
    (hm : ∀ (φ : J × I → Triple A B C) (h : ∀ i, unitVec (φ i)),
      (∀ i, V i = √(born (V i)) • φ i) →
      LocalMove (fun i => born (V i)) x (fun i => wire (φ i) (h i)))
    (N : J → Processor A B C G X Y Z)
    (hn : ∀ j (ψ : Triple A B C) (h : unitVec ψ), Realized q (wire ψ h) (N j (ket ψ))) :
    Realized q x (∑ j, N j (T j)) := by
  have ht : ∑ i, born (V i) = 1 := by
    simpa only [hr,trace_sum,Complex.re_sum,born,Fintype.sum_prod_type] using hs
  obtain ⟨φ,h,hv⟩ := normalize_branches ht
  have he : ∑ j, N j (T j) = ∑ i : J × I, born (V i) • N i.1 (ket (φ i)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [hr,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_smul,← ket_scale (born_nonneg (V (j,i)))]
    have hu : V (j,i) = ((√(born (V (j,i)))) : ℂ) • φ (j,i) := by
      apply Eq.trans (hv _)
      ext; simp [Complex.real_smul]
    exact congrArg (fun m => N j (ket m)) hu
  rw [he]
  exact realize_mix (fun i => born_nonneg _) ht (hm φ h hv) (fun i => hn i.1 _ (h i))


theorem realizeA {ψ : Triple A B C} (h : unitVec ψ) {Φ : J → Channel A D} (hop : Operation Φ)
    (N : J → Processor D B C G X Y Z)
    (hn : ∀ j (φ : Triple D B C) (g : unitVec φ), Realized q (wire φ g) (N j (ket φ))) :
    Realized q (wire ψ h) (∑ j, N j (onA (Φ j) (ket ψ))) := by
  obtain ⟨K,hK,he⟩ := operation_kraus hop
  refine realize_fork _ q _ (fun i => leftAct (K i) * ψ) ?_ (fun j => liftA ψ (he j)) ?_ N hn
  · rw [trace_onA hop]; exact (whole_state h).tr
  · intro φ g hg
    exact .first _ hK h g hg

theorem realizeB {ψ : Triple A B C} (h : unitVec ψ) {Φ : J → Channel B D} (hop : Operation Φ)
    (N : J → Processor A D C G X Y Z)
    (hn : ∀ j (φ : Triple A D C) (g : unitVec φ), Realized q (wire φ g) (N j (ket φ))) :
    Realized q (wire ψ h) (∑ j, N j (onB (Φ j) (ket ψ))) := by
  obtain ⟨K,hK,he⟩ := operation_kraus hop
  refine realize_fork _ q _ (fun i => rightAct (K i) * ψ) ?_ (fun j => liftB ψ (he j)) ?_ N hn
  · rw [trace_onB hop]; exact (whole_state h).tr
  · intro φ g hg
    exact .second _ hK h g hg

theorem realizeC {ψ : Triple A B C} (h : unitVec ψ) {Φ : J → Channel C D} (hop : Operation Φ)
    (N : J → Processor A B D G X Y Z)
    (hn : ∀ j (φ : Triple A B D) (g : unitVec φ), Realized q (wire φ g) (N j (ket φ))) :
    Realized q (wire ψ h) (∑ j, N j (onC (Φ j) (ket ψ))) := by
  obtain ⟨K,hK,he⟩ := operation_kraus hop
  refine realize_fork _ q _ (fun i => ψ * (conjug (K i))ᴴ) ?_ (fun j => liftC ψ (he j)) ?_ N hn
  · rw [trace_onC hop]; exact (whole_state h).tr
  · intro φ g hg
    exact .third _ (conjug_complete hK) h g hg


omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem weight_ABC (m : Payload A B C) :
    born (atA m) = born (atB m) ∧ born (atB m) = born (atC m) := by
  simp only [born,ket_trace,corr_self,Complex.ofReal_re,len2,vec,atA,atB,atC,of_apply,
    Fintype.sum_prod_type]
  constructor
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem weight_unit {ψ : Triple A B C} : unitVec ψ ↔ born ψ = 1 := by rw [born_reduced]; rfl

end Mregs
