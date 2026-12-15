import Mregs.Ratios

/-! A sum of weighted squares proves contraction of the resolvent quantity.
No strict positivity or invertibility assumption is required. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L] {R T X : Matrix I I ℂ} {a : ℝ}

def quad (T : Matrix I I ℂ) (U V : Matrix J I ℂ) : ℝ := (U*T*Vᴴ).trace.re

theorem quad_sym (h : T.PosSemidef) (U V : Matrix J I ℂ) : quad T U V = quad T V U := by
  have he := congrArg Complex.re (trace_conjTranspose (U*T*Vᴴ))
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h.isHermitian.eq,
    ← Matrix.mul_assoc] at he
  exact he.symm

theorem quad_le (h : T.PosSemidef) (U V : Matrix J I ℂ) :
    2 * quad T U V ≤ quad T U U + quad T V V := by
  have hh := (Complex.nonneg_iff.mp (h.mul_mul_conjTranspose_same (U-V)).trace_nonneg).1
  rw [Matrix.sub_mul,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re] at hh
  change 0 ≤ quad T U U - quad T U V - (quad T V U - quad T V V) at hh
  rw [quad_sym h V U] at hh
  linarith

def energy (R T : Matrix I I ℂ) (a : ℝ) (X : Matrix I I ℂ) :=
  quad T X X + a * quad R Xᴴ Xᴴ

theorem quad_push (T : Matrix I I ℂ) (K : Matrix J I ℂ) (Y : Matrix J J ℂ) :
    quad T (Y*K) (Y*K) = quad (pushOp K T) Y Y := by
  simp only [quad,push_apply,conjTranspose_mul,Matrix.mul_assoc]

theorem quad_total [DecidableEq I] {K : L → Matrix J I ℂ} (hK : Complete K)
    (T W : Matrix I I ℂ) : ∑ i, quad T (K i * W) (K i * W) = quad T W W := by
  have hh := congrArg Complex.re (push_trace hK (W*T*Wᴴ))
  simp only [quad,push_apply,conjTranspose_mul,Matrix.mul_assoc,Complex.re_sum] at hh ⊢
  exact hh

theorem dual_eq (hR : R.PosSemidef) (hT : T.PosSemidef)
    (hX : X*T + a • (R*X) = R) (K : Matrix J I ℂ) (Y : Matrix J J ℂ) :
    quad T (Y*K) (K*X) + a * quad R (K*Xᴴ) (Yᴴ*K) = (pushOp K R * Y).trace.re := by
  have hh := congrArg Matrix.conjTranspose hX
  rw [conjTranspose_add,conjTranspose_smul,conjTranspose_mul,conjTranspose_mul,
    hR.isHermitian.eq,hT.isHermitian.eq,star_trivial] at hh
  have he := congrArg (fun Z => (pushOp K Z * Y).trace.re) hh
  simp only [map_add,push_scale,Matrix.add_mul,smul_mul_assoc,trace_add,trace_smul,Complex.real_smul,
    Complex.add_re,Complex.re_ofReal_mul] at he
  rw [← he,quad,quad,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,push_apply,push_apply]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Y]
  simp only [Matrix.mul_assoc]

theorem energy_eq [DecidableEq I] (hR : R.PosSemidef) (hT : T.PosSemidef)
    (hX : X*T + a • (R*X) = R) : energy R T a X = (R * X).trace.re := by
  simpa only [push_apply,energy,one_mul,mul_one,conjTranspose_one] using
    dual_eq hR hT hX (1 : Matrix I I ℂ) X

theorem channel_contraction [DecidableEq I] {K : L → Matrix J I ℂ} (hK : Complete K)
    (ha : 0 < a) (hR : R.PosSemidef) (hT : T.PosSemidef) (hX : X*T + a • (R*X) = R)
    (Y : L → Matrix J J ℂ) :
    2 * ∑ i, (pushOp (K i) R * Y i).trace.re ≤ (R*X).trace.re +
      ∑ i, energy (pushOp (K i) R) (pushOp (K i) T) a (Y i) := by
  have hi (i) : 2 * (pushOp (K i) R * Y i).trace.re ≤
      quad T (K i * X) (K i * X) + a * quad R (K i * Xᴴ) (K i * Xᴴ) +
      energy (pushOp (K i) R) (pushOp (K i) T) a (Y i) := by
    have ht := quad_le hT (Y i * K i) (K i * X)
    have hr := quad_le hR (K i * Xᴴ) ((Y i)ᴴ * K i)
    rw [quad_push] at ht hr
    rw [← dual_eq hR hT hX,energy]
    linarith only [ht,mul_le_mul_of_nonneg_left hr ha.le]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    quad_total hK,quad_total hK,← energy,energy_eq hR hT hX] at hs
  exact hs

end Mregs
