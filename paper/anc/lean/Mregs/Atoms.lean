import Mregs.Cost

/-! Removal of weights from the implementation of the finite infimum. -/
noncomputable section
open Matrix Real
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B : Type} [Fintype A] [Fintype B] {p w c : ℝ} {T : Op A B}

theorem sch_scale (hp : 1 ≤ p) (hw : 0 ≤ w) (M : Matrix A B ℂ) :
    sch p ((w:ℂ) • M) = w * sch p M := by
  obtain ⟨u,v,h⟩ := exists_expansion M
  have he : Expansion ((w:ℂ) • M) (fun i => w * singular M i) u v := by
    refine ⟨fun i => mul_nonneg hw (h.pos i),h.left,h.right,?_,?_⟩
    · intro i
      rw [amplitude,Matrix.smul_mulVec,corr,dotProduct_smul,smul_eq_mul,← corr,
        ← amplitude,h.matchAmp,Complex.ofReal_mul]
    · intro x
      rw [Matrix.smul_mulVec,h.reconstruct,Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul,Complex.ofReal_mul,mul_assoc]
  have hp0 : 0 < p := by linarith
  rw [sch,mass_expansion hp he]
  simp only [Real.mul_rpow hw (singular_nonneg M _),← Finset.mul_sum]
  change (w^p * mass p M)^(1/p) = _
  rw [Real.mul_rpow (Real.rpow_nonneg hw _) (mass_nn p M),← Real.rpow_mul hw,
    mul_one_div_cancel hp0.ne',Real.rpow_one]
  rfl

omit [Fintype A] [Fintype B] in
theorem ket_scale (hw : 0 ≤ w) (M : Matrix A B ℂ) :
    ket ((√w:ℂ) • M) = w • ket M := by
  ext
  simp only [ket,vecMulVec_apply,vec,Matrix.smul_apply,Pi.star_apply,smul_eq_mul,
    star_mul,Complex.real_smul,Complex.star_def,Complex.conj_ofReal]
  have hh : (√w : ℂ)^2 = (w:ℂ) := by rw [← Complex.ofReal_pow,Real.sq_sqrt hw]
  rw [← hh] -- replace the single external scale
  ring

/-- The two ways of enumerating the prices in equation (10) agree. -/
theorem paid_iff_finite (hp : 1 ≤ p) :
    Paid p T c ↔ ∃ (I : Type) (_ : Fintype I) (M : I → Matrix A B ℂ),
      T = ∑ i, ket (M i) ∧ c = ∑ i, sch p (M i) ^ 2 := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨Empty,inferInstance,fun _ => 0,by simp,by simp⟩
    | pure M => exact ⟨Unit,inferInstance,fun _ => M,by simp,by simp⟩
    | join _ _ h g =>
      obtain ⟨I,f,M,rfl,rfl⟩ := h
      obtain ⟨J,g,N,rfl,rfl⟩ := g
      exact ⟨I ⊕ J,inferInstance,Sum.elim M N,by simp [Fintype.sum_sum_type],
        by simp [Fintype.sum_sum_type]⟩
    | @weight T c w hw _ h =>
      obtain ⟨I,f,M,rfl,rfl⟩ := h
      refine ⟨I,f,fun i => (√w:ℂ) • M i,?_,?_⟩
      · simp only [ket_scale hw,Finset.smul_sum]
      · simp only [sch_scale hp (Real.sqrt_nonneg w),mul_pow,Real.sq_sqrt hw,Finset.mul_sum]
  · rintro ⟨I,f,M,rfl,rfl⟩
    exact paid_sum _ _ _ fun _ _ => .pure _

end Mregs
