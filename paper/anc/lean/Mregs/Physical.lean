import Mregs.Entropy

/-! The first two displays of the paper use the split AB versus C. A pure
vector is stored with its AB coordinates as rows and C coordinates as columns. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

abbrev Triple (A B C : Type) := Matrix (A × B) C ℂ

variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] {d p : ℝ}

def reduced (ψ : Triple A B C) : Op A B := ψ * ψᴴ
def unitVec (ψ : Triple A B C) : Prop := (reduced ψ).trace.re = 1
def productVec (ψ : Triple A B C) (φ : Triple D E F) : Triple (A × D) (B × E) (C × F) :=
  .of fun i j => ψ (i.1.1,i.2.1) j.1 * φ (i.1.2,i.2.2) j.2
def pureCost (p : ℝ) (ψ : Triple A B C) := marginal p (expect (reduced ψ))

omit [DecidableEq A] [DecidableEq B] in
theorem reduced_psd (ψ : Triple A B C) : (reduced ψ).PosSemidef :=
  posSemidef_self_mul_conjTranspose ψ

theorem pure_normal {ψ : Triple A B C} (h : unitVec ψ) : Normal (expect (reduced ψ)) :=
  expect_normal (reduced_psd ψ) h

omit [Fintype A] [Fintype B] [Fintype D] [Fintype E] [DecidableEq A] [DecidableEq B] in
theorem reduced_product (ψ : Triple A B C) (φ : Triple D E F) :
    reduced (productVec ψ φ) = grouped (reduced ψ) (reduced φ) := by
  ext i j
  simp only [reduced,productVec,grouped,mul_apply,conjTranspose_apply,of_apply,
    star_mul,Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def records (d : ℝ) : Triple Bool Bool Bool :=
  .of fun i c => (√(prob d (if c then -1 else 1) / (1+1)) : ℂ) *
    twoDiag 1 (if c then -1 else 1) i.1 i.2

def rho (d : ℝ) := prob d 1 • bell 1 + prob d (-1) • bell (-1)

theorem reduced_records (hd : d ∈ Ioo (0:ℝ) 1) : reduced (records d) = rho d := by
  have hh (e : ℝ) (he : e = 1 ∨ e = -1) :
      (√(prob d e / (1+1)) : ℂ)^2 = (prob d e : ℂ) / (1+1) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (div_nonneg (prob_pos hd he).le (by norm_num))]
    push_cast
    rfl
  ext i j
  simp only [reduced,records,rho,bell,ket,vecMulVec_apply,vec,mul_apply,conjTranspose_apply,
    Matrix.add_apply,Matrix.smul_apply,Pi.star_apply,Complex.real_smul,of_apply,Fintype.sum_bool,
    Bool.false_eq_true,ite_true,ite_false,Complex.star_def,map_mul,Complex.conj_ofReal]
  push_cast
  linear_combination
    (twoDiag 1 1 i.1 i.2 * (starRingEnd ℂ) (twoDiag 1 1 j.1 j.2)) * hh 1 (.inl rfl) +
    (twoDiag 1 (-1) i.1 i.2 * (starRingEnd ℂ) (twoDiag 1 (-1) j.1 j.2)) * hh (-1) (.inr rfl)

theorem bell_trace (e : ℝ) (he : e = 1 ∨ e = -1) : (bell e).trace = 1 := by
  rcases he with rfl|rfl <;>
    norm_num [trace,diag_apply,bell,ket,vec,vecMulVec_apply,twoDiag,diagonal_apply,
      Fintype.sum_prod_type,one_apply,Complex.real_smul]

theorem records_unit (hd : d ∈ Ioo (0:ℝ) 1) : unitVec (records d) := by
  rw [unitVec,reduced_records hd,rho,trace_add,trace_smul,trace_smul,bell_trace 1 (.inl rfl),
    bell_trace (-1) (.inr rfl),← add_smul,probs,one_smul,Complex.one_re]

omit [DecidableEq A] [DecidableEq B] in
theorem trace_clip (e : ℝ) (S : Op A B) (T : Op (Bool × A) (Bool × B)) :
    (grouped (bell e) S * T).trace = (S * clip e T).trace := by
  simp only [trace,diag_apply,mul_apply,grouped,of_apply,clip,slot,LinearMap.coe_mk,
    AddHom.coe_mk,Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro f _
  simp [bell,ket,vec,vecMulVec_apply,twoDiag,Complex.real_smul]
  ring


theorem record_density (d : ℝ) (S : Op A B) :
    expect (grouped (rho d) S) = withRecord d (expect S) := by
  have hh : grouped (rho d) S = prob d 1 • grouped (bell 1) S +
      prob d (-1) • grouped (bell (-1)) S := by
    ext
    simp only [grouped,rho,of_apply,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
    ring
  rw [hh]
  apply LinearMap.ext
  intro T
  simp only [expect,withRecord,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,add_mul,smul_mul_assoc,trace_add,trace_smul,
    Complex.add_re,Complex.real_smul,Complex.re_ofReal_mul,trace_clip]

/-- Proposition 5.2 (16) on arbitrary bipartite density matrices. -/
theorem product_divergence (hd : d ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (1:ℝ) 2)
    (S : Op A B) (hs : S.PosSemidef) (ht : S.trace.re = 1) :
    divergence p (expect (grouped (rho d) S)) = divergence p (expect S) +
      prob d 1 * bits (witness p (radius d p) 1) +
      prob d (-1) * bits (witness p (radius d p) (-1)) := by
  rw [record_density,exact_divergence (expect_normal hs ht) hd hp,shift,add_assoc]

/-- Proposition 5.2 (17) with every finite-dimensional pure spectator. -/
theorem pure_increment (hd : d ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (1:ℝ) 2)
    (Y : Triple A B C) (hY : unitVec Y) :
    pureCost p (productVec (records d) Y) - pureCost p Y = curve d p := by
  rw [pureCost,pureCost,reduced_product,reduced_records hd,record_density]
  exact (spectator_value (pure_normal hY) hd hp).2

end Mregs
