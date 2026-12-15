import Mregs.Cut

/-! Pure branches of local instruments. For the third party V is the
complex conjugate of the physical Kraus matrix, so the action is ψ V†. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {R T : Op A B} {S : Op C D} {p : ℝ}

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  {w : I → ℝ} {ψ : Triple A B C}

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem reduce_scale {w : ℝ} (hw : 0 ≤ w) (φ : Triple A B C) :
    reduced (√w • φ) = w • reduced φ := by
  rw [reduced,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← sq,Real.sq_sqrt hw]
  rfl

omit [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem other_scale {w : ℝ} (hw : 0 ≤ w) (φ : Triple A B C) :
    other (√w • φ) = w • other φ := by
  have he : wide (√w • φ) = √w • wide φ := rfl
  rw [other,he,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,
    Real.sq_sqrt hw]
  rfl

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
  [Fintype D] [Fintype E] [Fintype C] in
theorem wide_mul (M : Matrix (D × E) (A × B) ℂ) (ψ : Triple A B C) :
    wide (M * ψ) = M * wide ψ := rfl

omit [Fintype C] [DecidableEq I] [DecidableEq C] [DecidableEq D] [DecidableEq E] in
theorem other_average {K : I → Matrix (D × E) (A × B) ℂ} (hK : Complete K)
    {φ : I → Triple D E C} (hw : ∀ i, 0 ≤ w i) (he : ∀ i, K i * ψ = √(w i) • φ i) :
    ∑ i, w i • other (φ i) = other ψ := by
  have hh (i) : w i • other (φ i) = (wide ψ)ᴴ * ((K i)ᴴ * K i) * wide ψ := by
    rw [← other_scale (hw i),← he,other,wide_mul,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [hh,← Matrix.sum_mul,← Matrix.mul_sum,show ∑ i, (K i)ᴴ * K i = 1 from hK,
    Matrix.mul_one]
  rfl

theorem moveAB (hp : p ∈ Ioc (1:ℝ) 2) {K : I → Matrix (D × E) (A × B) ℂ} (hK : Complete K)
    (hk : ∀ T : Op A B, T.PosSemidef → ∑ i, cost p (pushOp (K i) T) ≤ cost p T)
    (h : unitVec ψ) {φ : I → Triple D E C} (g : ∀ i, unitVec (φ i))
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, K i * ψ = √(w i) • φ i) :
    ∑ i, w i * pureCost p (φ i) ≤ pureCost p ψ := by
  have hh (i) : output id K (reduced ψ) i = w i • reduced (φ i) := by
    rw [← reduce_scale (hw i),← he,output,Finset.sum_filter]
    simp [push_apply,reduced,conjTranspose_mul,Matrix.mul_assoc]
  have hW := divergence_average hp hK id
    (fun T hT => (flag_cost p id hT).trans (hk T hT)) (pure_state h) (fun i => pure_state (g i)) hw hh
  have hZ := entropy_concave (fun i => other_state (g i)) hw (other_state h) (other_average hK hw he)
  simp only [pureCost,marginal,← other_entropy h,← other_entropy (g _),mul_add,
    Finset.sum_add_distrib] at hZ ⊢
  exact add_le_add hZ hW

theorem moveA (hp : p ∈ Ioc (1:ℝ) 2) {V : I → Matrix D A ℂ} (hV : Complete V)
    (h : unitVec ψ) {φ : I → Triple D B C} (g : ∀ i, unitVec (φ i))
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, leftAct (V i) * ψ = √(w i) • φ i) :
    ∑ i, w i * pureCost p (φ i) ≤ pureCost p ψ :=
  moveAB hp (left_complete B hV) (fun _ hT => cost_left hp hV hT) h g hw he

theorem moveB (hp : p ∈ Ioc (1:ℝ) 2) {V : I → Matrix D B ℂ} (hV : Complete V)
    (h : unitVec ψ) {φ : I → Triple A D C} (g : ∀ i, unitVec (φ i))
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, rightAct (V i) * ψ = √(w i) • φ i) :
    ∑ i, w i * pureCost p (φ i) ≤ pureCost p ψ :=
  moveAB hp (right_complete A hV) (fun _ hT => cost_right hp hV hT) h g hw he

omit [DecidableEq I] [DecidableEq D] in
theorem moveC (hp : p ∈ Ioc (1:ℝ) 2) {V : I → Matrix D C ℂ} (hV : Complete V)
    (h : unitVec ψ) {φ : I → Triple A B D} (g : ∀ i, unitVec (φ i))
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, ψ * (V i)ᴴ = √(w i) • φ i) :
    ∑ i, w i * pureCost p (φ i) ≤ pureCost p ψ := by
  apply marginal_concave hp (fun i => pure_state (g i)) hw (pure_state h)
  have hh (i) : w i • reduced (φ i) = ψ * ((V i)ᴴ * V i) * ψᴴ := by
    rw [← reduce_scale (hw i),← he,reduced,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  simp only [hh,← Matrix.sum_mul,← Matrix.mul_sum,show ∑ i, (V i)ᴴ * V i = 1 from hV,
    Matrix.mul_one]
  rfl


variable {F G H : Type} [Fintype F] [Fintype G] [Fintype H]
  [DecidableEq F] [DecidableEq G] [DecidableEq H]

omit [Fintype A] [Fintype B] [Fintype C] [Fintype F] [Fintype G] [Fintype H]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq F] [DecidableEq G] [DecidableEq H] in
theorem prod_scale (r : ℝ) (ψ : Triple A B C) (Y : Triple F G H) :
    productVec (r • ψ) Y = r • productVec ψ Y := by
  ext; simp [productVec,Complex.real_smul,mul_assoc]

omit [Fintype C] [Fintype D] [Fintype H] [DecidableEq A] [DecidableEq C] [DecidableEq D]
  [DecidableEq H] in
theorem prod_left (V : Matrix D A ℂ) (ψ : Triple A B C) (Y : Triple F G H) :
    leftAct (leftAct V) * productVec ψ Y = productVec (leftAct V * ψ) Y := by
  ext
  simp [leftAct,tens,productVec,mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    Finset.sum_mul,mul_assoc]

omit [Fintype C] [Fintype D] [Fintype H] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq H] in
theorem prod_right (V : Matrix D B ℂ) (ψ : Triple A B C) (Y : Triple F G H) :
    rightAct (leftAct V) * productVec ψ Y = productVec (rightAct V * ψ) Y := by
  ext
  simp [rightAct,leftAct,tens,productVec,mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    Finset.sum_mul,mul_assoc]

omit [Fintype A] [Fintype B] [Fintype D] [Fintype F] [Fintype G] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] [DecidableEq F] [DecidableEq G] in
theorem prod_last (V : Matrix D C ℂ) (ψ : Triple A B C) (Y : Triple F G H) :
    productVec ψ Y * (leftAct V)ᴴ = productVec (ψ * Vᴴ) Y := by
  ext
  simp [leftAct,tens,productVec,mul_apply,Fintype.sum_prod_type,Matrix.one_apply,conjTranspose_apply,
    Finset.mul_sum,apply_ite (starRingEnd ℂ),mul_assoc,mul_comm,mul_left_comm]

end Mregs
