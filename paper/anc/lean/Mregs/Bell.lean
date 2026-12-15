import Mregs.Compression

/-! The comparison on the two-qubit system and its action on an auxiliary pair. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {p r d e : ℝ} {T : Op A B} {S : Op C D}

theorem grouped_psd (h : T.PosSemidef) (g : S.PosSemidef) : (grouped T S).PosSemidef := by
  obtain ⟨_,ht⟩ := paid_exists 1 h
  obtain ⟨_,hs⟩ := paid_exists 1 g
  exact paid_psd (paid_tens le_rfl ht hs)

theorem grouped_ball (hp : 1 ≤ p) (h : Ball p T) (g : Ball p S) : Ball p (grouped T S) :=
  ⟨grouped_psd h.1 g.1,(cost_tens hp h.1 g.1).trans
    ((mul_le_of_le_one_left (cost_nn p g.1) h.2).trans g.2)⟩

def twoDiag (a b : ℝ) : Matrix Bool Bool ℂ :=
  diagonal (fun i => if i then (b : ℂ) else (a : ℂ))
def bell (e : ℝ) : Op Bool Bool := (1/(1+1):ℝ) • ket (twoDiag 1 e)
def comparison (p r : ℝ) : Op Bool Bool :=
  tau p r 1 • bell 1 + tau p r (-1) • bell (-1)
def outside : Op Bool Bool :=
  vecMulVec (key (false,true)) (star (key (false,true))) +
  vecMulVec (key (true,false)) (star (key (true,false)))

theorem bell_psd (e : ℝ) : (bell e).PosSemidef :=
  (posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/(1+1))

theorem outside_psd : outside.PosSemidef :=
  (posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)

theorem bell_complete : bell 1 + bell (-1) + outside = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [bell,outside,twoDiag,key,diagonal_apply,ket,vecMulVec_apply,vec,one_apply,Complex.real_smul,Pi.single_apply]

theorem comparison_decomp (p r : ℝ) :
    comparison p r = (1 / (2 * (1+r^p) ^ (2/p)) : ℝ) •
      (ket (twoDiag 1 r) + ket (twoDiag r 1)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [comparison,bell,tau,twoDiag,diagonal_apply,ket,vecMulVec_apply,vec,Complex.real_smul] <;> ring

theorem twoDiag_cost (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sch p (twoDiag a b)^2 = (a^p+b^p)^(2/p) := by
  have hs (i : Bool) : 0 ≤ if i then b else a := by cases i <;> assumption
  have he := sch_diagonal hp hs
  simp only [apply_ite (Complex.ofReal),Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true] at he
  rw [twoDiag,he,add_comm,← Real.rpow_mul_natCast (by positivity)]
  congr 1
  push_cast
  ring

/-- Feasibility in Lemma 4.2, including the two explicit rank-one atoms. -/
theorem comparison_paid (hp : 1 ≤ p) (hr : r ∈ Ioo (0 : ℝ) 1) :
    Paid p (comparison p r) 1 := by
  have h0 := hr.1
  have hn : 0 < (1+r^p) ^ (2/p) := by positivity
  have hh := ((Paid.pure (p := p) (twoDiag 1 r)).join
    (Paid.pure (twoDiag r 1))).weight (show (0:ℝ) ≤ 1 / (2 * (1+r^p) ^ (2/p)) by positivity)
  rw [← comparison_decomp,twoDiag_cost hp zero_le_one h0.le,twoDiag_cost hp h0.le zero_le_one,
    Real.one_rpow,add_comm (r^p) 1] at hh
  convert hh using 1
  field_simp
  ring

theorem comparison_ball (hp : 1 ≤ p) (hr : r ∈ Ioo (0 : ℝ) 1) :
    Ball p (comparison p r) :=
  ⟨paid_psd (comparison_paid hp hr),cost_le (comparison_paid hp hr)⟩

def liftOp (P : Op Bool Bool) : Op A B →ₗ[ℝ] Op (Bool × A) (Bool × B) where
  toFun := grouped P
  map_add' T U := by ext; simp [grouped,mul_add]
  map_smul' a T := by ext; simp [grouped,Complex.real_smul,mul_left_comm]

omit [Fintype A] [Fintype B] in
theorem lift_complete [DecidableEq A] [DecidableEq B] :
    liftOp (bell 1) (1 : Op A B) + liftOp (bell (-1)) 1 + liftOp outside 1 = 1 := by
  have h : ∀ P Q : Op Bool Bool, liftOp P (1 : Op A B) + liftOp Q 1 = liftOp (P+Q) 1 := by
    intros; ext; simp [liftOp,grouped,add_mul]
  rw [h,h,bell_complete]
  ext ⟨⟨i,j⟩,⟨k,l⟩⟩ ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp [liftOp,grouped,one_apply,mul_ite]
  split_ifs <;> simp_all

omit [Fintype A] [Fintype B] in
theorem lift_comparison (p r : ℝ) (T : Op A B) :
    tau p r 1 • liftOp (bell 1) T + tau p r (-1) • liftOp (bell (-1)) T =
      grouped (comparison p r) T := by
  ext
  simp only [liftOp,grouped,comparison,LinearMap.coe_mk,AddHom.coe_mk,of_apply,Matrix.add_apply,
    Matrix.smul_apply,Complex.real_smul]
  ring

omit [Fintype A] [Fintype B] in
theorem clip_bell (T : Op A B) (e f : ℝ) :
    clip e (liftOp (bell f) T) = (((1+e*f)^2/4:ℝ) • T) := by
  ext i j
  simp [liftOp,grouped,clip,slot,bell,ket,vecMulVec_apply,vec,twoDiag,diagonal_apply,Complex.real_smul]
  ring

omit [Fintype A] [Fintype B] in
theorem clip_outside (T : Op A B) (e : ℝ) : clip e (liftOp outside T) = 0 := by
  ext i j
  simp [liftOp,grouped,clip,slot,outside,vecMulVec_apply,key,Pi.single_apply]

end Mregs
