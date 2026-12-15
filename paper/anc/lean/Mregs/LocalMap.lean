import Mregs.Choi

/-! Matrix entries of a local completely positive map on the full density
operator. The untouched coordinates may be entangled with the acted-on one. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

def onA (Φ : Channel A D) (T : Joint A B C) : Joint D B C :=
  .of fun i j => Φ (.of fun a b => T ((a,i.1.2),i.2) ((b,j.1.2),j.2)) i.1.1 j.1.1
def onB (Φ : Channel B D) (T : Joint A B C) : Joint A D C :=
  .of fun i j => Φ (.of fun a b => T ((i.1.1,a),i.2) ((j.1.1,b),j.2)) i.1.2 j.1.2
def onC (Φ : Channel C D) (T : Joint A B C) : Joint A B D :=
  .of fun i j => Φ (.of fun a b => T (i.1,a) (j.1,b)) i.2 j.2

def conjug (K : Matrix D C ℂ) : Matrix D C ℂ := Kᴴᵀ

omit [DecidableEq D] [Fintype C] in
theorem conjug_complete {K : I → Matrix D C ℂ} (h : Complete K) :
    Complete (fun i => conjug (K i)) := by
  have hh := congrArg transpose (show ∑ i, (K i)ᴴ * K i = 1 from h)
  rw [transpose_sum,transpose_one] at hh
  unfold Complete
  have he (i) : (conjug (K i))ᴴ = (K i)ᵀ := by ext; simp [conjug]
  simp only [he]
  simpa only [transpose_mul,conjug] using hh

omit [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] in
theorem push_outer (K : Matrix D A ℂ) (x y : A → ℂ) :
    pushOp K (vecMulVec x (star y)) = vecMulVec (K *ᵥ x) (star (K *ᵥ y)) := by
  rw [push_apply,mul_vecMulVec,vecMulVec_mul,star_mulVec]

omit [DecidableEq A] [DecidableEq C] [DecidableEq D] [Fintype C] [Fintype D] in
theorem liftA (ψ : Triple A B C) {Φ : Channel A D} {K : I → Matrix D A ℂ}
    (h : ∀ T, Φ T = ∑ i, pushOp (K i) T) :
    onA Φ (ket ψ) = ∑ i, ket (leftAct (K i) * ψ) := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩
  change Φ (vecMulVec (fun u => ψ (u,b) c) (star (fun u => ψ (u,y) z))) a x = _
  rw [h,Matrix.sum_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [push_outer]
  simp [vecMulVec_apply,ket,vec,leftAct,tens,mul_apply,Matrix.one_apply,Fintype.sum_prod_type,
    mulVec,dotProduct]

omit [DecidableEq B] [DecidableEq C] [DecidableEq D] [Fintype C] [Fintype D] in
theorem liftB (ψ : Triple A B C) {Φ : Channel B D} {K : I → Matrix D B ℂ}
    (h : ∀ T, Φ T = ∑ i, pushOp (K i) T) :
    onB Φ (ket ψ) = ∑ i, ket (rightAct (K i) * ψ) := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩
  change Φ (vecMulVec (fun u => ψ (a,u) c) (star (fun u => ψ (x,u) z))) b y = _
  rw [h,Matrix.sum_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [push_outer]
  simp [vecMulVec_apply,ket,vec,rightAct,tens,mul_apply,Matrix.one_apply,Fintype.sum_prod_type,
    mulVec,dotProduct]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [Fintype A] [Fintype B] [Fintype D] in
theorem liftC (ψ : Triple A B C) {Φ : Channel C D} {K : I → Matrix D C ℂ}
    (h : ∀ T, Φ T = ∑ i, pushOp (K i) T) :
    onC Φ (ket ψ) = ∑ i, ket (ψ * (conjug (K i))ᴴ) := by
  ext ⟨a,c⟩ ⟨x,z⟩
  change Φ (vecMulVec (fun u => ψ a u) (star (fun u => ψ x u))) c z = _
  rw [h,Matrix.sum_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [push_outer]
  simp [vecMulVec_apply,ket,vec,conjug,mul_apply,mulVec,dotProduct,mul_comm]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem trace_onA {Φ : J → Channel A D} (h : Operation Φ) (T : Joint A B C) :
    ∑ j, (onA (Φ j) T).trace = T.trace := by
  have he (b : B) (c : C) := h.total (.of fun a a' => T ((a,b),c) ((a',b),c))
  simp only [trace,diag_apply,of_apply] at he
  simp only [onA,trace,diag_apply,of_apply,Fintype.sum_prod_type]
  simp_rw [Finset.sum_comm (γ := D) (α := B)]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := D) (α := C),Finset.sum_comm (γ := J) (α := C)]
  simp only [he]
  rw [Finset.sum_comm (γ := A)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm


omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem trace_onB {Φ : J → Channel B D} (h : Operation Φ) (T : Joint A B C) :
    ∑ j, (onB (Φ j) T).trace = T.trace := by
  have he (a : A) (c : C) := h.total (.of fun b b' => T ((a,b),c) ((a,b'),c))
  simp only [trace,diag_apply,of_apply] at he
  simp only [onB,trace,diag_apply,of_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := D) (α := C),Finset.sum_comm (γ := J) (α := C)]
  simp only [he]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem trace_onC {Φ : J → Channel C D} (h : Operation Φ) (T : Joint A B C) :
    ∑ j, (onC (Φ j) T).trace = T.trace := by
  have he (a : A × B) := h.total (.of fun b b' => T (a,b) (a,b'))
  simp only [trace,diag_apply,of_apply] at he
  simp only [onC,trace,diag_apply,of_apply,Fintype.sum_prod_type (α₁ := A × B)]
  rw [Finset.sum_comm]
  simp only [he]

def born (ψ : Triple A B C) := (ket ψ).trace.re

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem born_nonneg (ψ : Triple A B C) : 0 ≤ born ψ :=
  (Complex.nonneg_iff.mp (ket_ps ψ).trace_nonneg).1

theorem born_reduced (ψ : Triple A B C) : born ψ = (reduced ψ).trace.re := by
  have ht := push_trace (last_complete (A := A × B) (B := C)) (ket ψ)
  rw [← trace_sum,← reduceLast,reduce_pure] at ht
  exact congrArg Complex.re ht.symm

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem born_zero {ψ : Triple A B C} (h : born ψ = 0) : ψ = 0 := by
  have hx := ket_trace ψ
  rw [trace_real (ket_ps ψ),show (ket ψ).trace.re = 0 from h,Complex.ofReal_zero] at hx
  have hz := corr_zero _ hx.symm
  ext i j
  exact congrFun hz (i,j)

theorem normalize_pos {ψ : Triple A B C} (h : 0 < born ψ) :
    ∃ φ : Triple A B C, unitVec φ ∧ ψ = √(born ψ) • φ := by
  refine ⟨√((born ψ)⁻¹) • ψ,?_,?_⟩
  · rw [unitVec,reduce_scale (by positivity),trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
      ← born_reduced,inv_mul_cancel₀ h.ne']
  · rw [Real.sqrt_inv,smul_inv_smul₀ (Real.sqrt_pos_of_pos h).ne']

theorem normalize_branches {X : I → Triple A B C} (ht : ∑ i, born (X i) = 1) :
    ∃ φ : I → Triple A B C, (∀ i, unitVec (φ i)) ∧ ∀ i, X i = √(born (X i)) • φ i := by
  have hh : ∃ i, 0 < born (X i) := by
    by_contra! hn
    have hs := Finset.sum_nonpos (s := Finset.univ) fun i _ => hn i
    linarith
  obtain ⟨k,hk⟩ := hh
  obtain ⟨z,hz,_⟩ := normalize_pos hk
  have he (i) : ∃ v : Triple A B C, unitVec v ∧ X i = √(born (X i)) • v := by
    rcases (born_nonneg (X i)).eq_or_lt with h|h
    · exact ⟨z,hz,by rw [← h,Real.sqrt_zero,zero_smul,born_zero h.symm]⟩
    exact normalize_pos h
  choose φ hφ hr using he
  exact ⟨φ,hφ,hr⟩

end Mregs
