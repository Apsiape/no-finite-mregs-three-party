import Mregs.Systems

/-! Coordinate changes are deterministic local instruments. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
  [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq E] [DecidableEq F] {p : ℝ}

def perm (e : A ≃ B) : Matrix A B ℂ := .of fun i j => if e i = j then 1 else 0

omit [DecidableEq A] in
theorem perm_complete (e : A ≃ B) : Complete (fun _ : Unit => perm e) := by
  unfold Complete
  rw [Fintype.sum_unique]
  ext i j
  rw [mul_apply,← e.symm.sum_comp]
  simp [perm,conjTranspose_apply,one_apply,apply_ite (starRingEnd ℂ)]
  simp only [eq_comm (a := j) (b := i)]

omit [DecidableEq C] [DecidableEq D] [DecidableEq E] in
theorem unit_after {K : Matrix (D × E) (A × B) ℂ}
    (h : Complete (fun _ : Unit => K)) {ψ : Triple A B C} (hψ : unitVec ψ) : unitVec (K*ψ) := by
  have ht := push_trace h (reduced ψ)
  rw [Fintype.sum_unique] at ht
  have he : reduced (K * ψ) = pushOp K (reduced ψ) := by
    simp [reduced,conjTranspose_mul,push_apply,Matrix.mul_assoc]
  rw [unitVec,he,ht]; exact hψ

omit [DecidableEq C] in
theorem permutation_le (hp : p ∈ Ioc (1:ℝ) 2) {ψ : Triple A B C} {φ : Triple D E F}
    (h : unitVec ψ) (g : unitVec φ) (a : A ≃ D) (b : B ≃ E) (c : C ≃ F)
    (he : ∀ i j k, ψ (i,j) k = φ (a i,b j) (c k)) : pureCost p ψ ≤ pureCost p φ := by
  let u := leftAct (perm a) * φ
  let v := rightAct (perm b) * u
  have hu : unitVec u := unit_after (left_complete E (perm_complete a)) g
  have hv : unitVec v := unit_after (right_complete A (perm_complete b)) hu
  have h1 := moveA hp (perm_complete a) g (fun _ => hu) (w := fun _ => 1)
    (fun _ => zero_le_one) (fun _ => by simp [u])
  have h2 := moveB hp (perm_complete b) hu (fun _ => hv) (w := fun _ => 1)
    (fun _ => zero_le_one) (fun _ => by simp [v])
  have he' : v * (perm c)ᴴ = ψ := by
    ext ⟨i,j⟩ k
    simp [v,u,perm,leftAct,rightAct,tens,conjTranspose_apply,mul_apply,
      Fintype.sum_prod_type,Matrix.one_apply,apply_ite (starRingEnd ℂ),he]
  have h3 := moveC hp (perm_complete c) hv (fun _ => h) (w := fun _ => 1)
    (fun _ => zero_le_one) (fun _ => by simp [he'])
  simpa using (show ∑ _ : Unit, (1:ℝ)*pureCost p ψ ≤ pureCost p φ from
    h3.trans (by simpa using h2.trans (by simpa using h1)))

theorem reindex_cost (hp : p ∈ Ioc (1:ℝ) 2) {x y : Input} (hr : rename x y) :
    pureCost p x.ψ = pureCost p y.ψ := by
  have side {x y : Input} (h : rename x y) : pureCost p x.ψ ≤ pureCost p y.ψ := by
    obtain ⟨a,b,c,he⟩ := h
    exact permutation_le hp x.unit y.unit a b c he
  exact le_antisymm (side hr) (side (rename_symm hr))

theorem closed_parameter (p : Parameter) : p.val ∈ Ioc (1:ℝ) 2 :=
  ⟨p.property.1,p.property.2.le⟩

def resourceCost (p : Parameter) : Register → ℝ :=
  Quotient.lift (fun x : Input => pureCost p.val x.ψ) (fun _ _ h => reindex_cost (closed_parameter p) h)

theorem resource_bound (p : Parameter) : BoundedGains (resourceCost p) width := by
  constructor
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      change pureCost p.val (productVec x.ψ y.ψ) - pureCost p.val y.ψ ∈ Icc 0 (logSize x)
      rw [pureCost,pureCost,reduced_product]
      exact inc_range (closed_parameter p) (pure_state x.unit) (pure_state y.unit)

def measureE (p : Parameter) := additiveMean (resource_bound p)

theorem measure_bounds (p : Parameter) (x : Register) : 0 ≤ measureE p x ∧ measureE p x ≤ width x :=
  mean_range ((resource_bound p).bounded x)

theorem measure_modulus (p : Parameter) {ψ φ : Triple A B C} (h : unitVec ψ) (g : unitVec φ) :
    |measureE p (reg (pack ψ h)) - measureE p (reg (pack φ g))| ≤
      penalty (bits (Fintype.card (A × B))) (pureDist ψ φ) := by
  apply mean_close (resource_bound p)
  intro z
  induction z using Quotient.inductionOn with
  | _ z => exact pure_modulus (closed_parameter p) h g z.unit

def family (d : Overlap) : Register := reg (pack (records d) (records_unit d.property))

theorem measure_family (d : Overlap) (p : Parameter) : measureE p (family d) = values d p := by
  change mean (difference (resourceCost p) (family d)) = _
  apply mean_constant
  intro y
  induction y using Quotient.inductionOn with
  | _ y => exact pure_increment d.property p.property y.ψ y.unit

theorem measure_independent : LinearIndependent ℝ (fun d p => measureE p (family d)) := by
  simp_rw [measure_family]
  exact values_independent

end Mregs
