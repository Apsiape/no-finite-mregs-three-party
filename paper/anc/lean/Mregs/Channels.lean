import Mregs.Instrument

/-! Finite local instruments, arbitrary outcome grouping and changing dimensions. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D X Z I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Z] [Fintype I] [Fintype J] {p : ℝ}

def pushOp (K : Matrix Z X ℂ) : Matrix X X ℂ →ₗ[ℂ] Matrix Z Z ℂ where
  toFun T := K * T * Kᴴ
  map_add' T U := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' a T := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

omit [Fintype Z] in
theorem push_apply (K : Matrix Z X ℂ) (T : Matrix X X ℂ) :
    pushOp K T = K * T * Kᴴ := rfl

theorem push_psd (K : Matrix Z X ℂ) {T : Matrix X X ℂ} (h : T.PosSemidef) :
    (pushOp K T).PosSemidef := h.mul_mul_conjTranspose_same _

omit [Fintype Z] in
theorem push_scale (K : Matrix Z X ℂ) (w : ℝ) (T : Matrix X X ℂ) :
    pushOp K (w • T) = w • pushOp K T := by rw [push_apply,push_apply,Matrix.mul_smul,Matrix.smul_mul]

omit [Fintype Z] in
theorem push_rank (K : Matrix Z X ℂ) (x : X → ℂ) :
    pushOp K (vecMulVec x (star x)) = vecMulVec (K *ᵥ x) (star (K *ᵥ x)) := by
  rw [push_apply,mul_vecMulVec,vecMulVec_mul,star_mulVec]

theorem push_trace [DecidableEq X] {K : J → Matrix Z X ℂ} (hk : Complete K) (T : Matrix X X ℂ) :
    ∑ j, (pushOp (K j) T).trace = T.trace := by
  simp only [push_apply,trace_mul_cycle (K _) T _,← Matrix.trace_sum,← Finset.sum_mul,
    show ∑ j, (K j)ᴴ * K j = 1 from hk,one_mul]

def leftAct [DecidableEq B] (V : Matrix C A ℂ) : Matrix (C × B) (A × B) ℂ := tens V 1
def rightAct [DecidableEq A] (V : Matrix D B ℂ) : Matrix (A × D) (A × B) ℂ := tens 1 V

omit [Fintype C] in
theorem left_vector [DecidableEq B] (V : Matrix C A ℂ) (M : Matrix A B ℂ) :
    (leftAct V) *ᵥ vec M = vec (V * M) := by
  funext i
  simp [mulVec,dotProduct,Fintype.sum_prod_type,leftAct,tens,vec,one_apply,mul_apply]

omit [Fintype D] in
theorem right_vector [DecidableEq A] (V : Matrix D B ℂ) (M : Matrix A B ℂ) :
    (rightAct V) *ᵥ vec M = vec (M * Vᵀ) := by
  funext i
  simp [mulVec,dotProduct,Fintype.sum_prod_type,rightAct,tens,vec,one_apply,mul_apply,mul_comm]

omit [Fintype A] [Fintype C] in
theorem tens_mul {L R : Type} (M : Matrix A B ℂ) (N : Matrix C D ℂ)
    (P : Matrix B L ℂ) (Q : Matrix D R ℂ) :
    tens M N * tens P Q = tens (M*P) (N*Q) := by
  ext
  simp only [tens,of_apply,mul_apply,Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem tens_star (M : Matrix A B ℂ) (N : Matrix C D ℂ) :
    (tens M N)ᴴ = tens Mᴴ Nᴴ := by
  ext; simp [tens]

omit [Fintype A] [Fintype B] in
theorem tens_id [DecidableEq A] [DecidableEq B] :
    tens (1 : Matrix A A ℂ) (1 : Matrix B B ℂ) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [tens,one_apply]
  split_ifs <;> simp_all

omit [Fintype A] in
theorem left_complete [DecidableEq A] (B : Type) [Fintype B] [DecidableEq B]
    {V : J → Matrix C A ℂ} (h : Complete V) :
    Complete (fun j => leftAct (B := B) (V j)) := by
  have hh : ∀ (W : J → Matrix A A ℂ), ∑ j, tens (W j) (1 : Matrix B B ℂ) = tens (∑ j, W j) 1 := by
    intro W; ext; simp [tens,Matrix.sum_apply,Finset.sum_mul]
  simp only [Complete,leftAct,tens_star,tens_mul,conjTranspose_one,one_mul,hh,
    show ∑ j, (V j)ᴴ * V j = 1 from h,tens_id]

omit [Fintype B] in
theorem right_complete [DecidableEq B] (A : Type) [Fintype A] [DecidableEq A]
    {V : J → Matrix D B ℂ} (h : Complete V) :
    Complete (fun j => rightAct (A := A) (V j)) := by
  have hh : ∀ (W : J → Matrix B B ℂ), ∑ j, tens (1 : Matrix A A ℂ) (W j) = tens 1 (∑ j, W j) := by
    intro W; ext; simp [tens,Matrix.sum_apply,Finset.mul_sum]
  simp only [Complete,rightAct,tens_star,tens_mul,conjTranspose_one,one_mul,hh,
    show ∑ j, (V j)ᴴ * V j = 1 from h,tens_id]


theorem cost_push {K : J → Matrix (C × D) (A × B) ℂ}
    (hK : ∀ M : Matrix A B ℂ, ∑ j, cost p (pushOp (K j) (ket M)) ≤ sch p M ^ 2)
    {T : Op A B} (h : T.PosSemidef) : ∑ j, cost p (pushOp (K j) T) ≤ cost p T := by
  apply le_cost h
  intro a ha
  clear h
  induction ha with
  | empty =>
    apply Finset.sum_nonpos
    intro j _
    rw [map_zero]
    exact cost_le .empty
  | pure M => exact hK M
  | @join T U a b ht hu ih ig =>
    apply le_trans _ (add_le_add ih ig)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      rw [map_add]
      exact cost_add p (push_psd _ (paid_psd ht)) (push_psd _ (paid_psd hu))
  | @weight T a w hw ht ih =>
    apply le_trans _ (mul_le_mul_of_nonneg_left ih hw)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [push_scale]
      exact cost_scale_le p (push_psd _ (paid_psd ht)) hw

theorem cost_left [DecidableEq A] [DecidableEq B] (hp : p ∈ Ioc (1:ℝ) 2)
    {V : J → Matrix C A ℂ} (hV : Complete V) {T : Op A B} (h : T.PosSemidef) :
    ∑ j, cost p (pushOp (leftAct (V j)) T) ≤ cost p T := by
  apply cost_push _ h
  intro M
  apply le_trans _ (sch_kraus hV hp M)
  apply Finset.sum_le_sum
  intro j _
  rw [ket,push_rank,left_vector]
  exact cost_le (.pure _)

theorem cost_right [DecidableEq A] [DecidableEq B] (hp : p ∈ Ioc (1:ℝ) 2)
    {V : J → Matrix D B ℂ} (hV : Complete V) {T : Op A B} (h : T.PosSemidef) :
    ∑ j, cost p (pushOp (rightAct (V j)) T) ≤ cost p T := by
  apply cost_push _ h
  intro M
  have hh := sch_kraus hV hp Mᵀ
  rw [sch_transpose hp.1.le] at hh
  apply le_trans _ hh
  apply Finset.sum_le_sum
  intro j _
  rw [ket,push_rank,right_vector,← sch_transpose hp.1.le,transpose_mul,transpose_transpose]
  exact cost_le (.pure _)

omit [Fintype I] in
theorem cost_sum (p : ℝ) (s : Finset I) (T : I → Op A B) (h : ∀ i, (T i).PosSemidef) :
    cost p (∑ i ∈ s, T i) ≤ ∑ i ∈ s, cost p (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact cost_le .empty
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (cost_add p (h i) (posSemidef_sum s (fun j _ => h j))).trans (add_le_add le_rfl ih)

theorem grouped_outcomes [DecidableEq I] (label : J → I) {T : J → Op A B}
    (h : ∀ j, (T j).PosSemidef) (p : ℝ) :
    ∑ i, cost p (∑ j, if label j = i then T j else 0) ≤ ∑ j, cost p (T j) := by
  apply le_trans (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => cost_sum p Finset.univ (fun j => if label j = i then T j else 0)
      (fun j => by split; exact h j; exact .zero)))
  have hz : cost p (0 : Op A B) = 0 := le_antisymm (cost_le .empty) (cost_nn p .zero)
  rw [Finset.sum_comm]
  simp only [apply_ite (cost p),hz,Finset.sum_ite_eq,Finset.mem_univ,ite_true,le_refl]

end Mregs
