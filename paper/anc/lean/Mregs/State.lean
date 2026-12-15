import Mregs.Bell

/-! The cost dominates trace. Finite-dimensional states act on effects by
positive normalized real-linear expectations. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] {p : ℝ}

theorem trace_mass (M : Matrix A B ℂ) : (ket M).trace = (mass 2 M : ℂ) := by
  classical
  have ht : (ket M).trace = (Mᴴ * M).trace := by
    rw [ket,trace_vecMulVec]
    simp only [trace,diag_apply,dotProduct,mul_apply,conjTranspose_apply,vec,Pi.star_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [ht,(posSemidef_conjTranspose_mul_self M).isHermitian.trace_eq_sum_eigenvalues,
    mass,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Real.rpow_two,singular,Real.sq_sqrt
      ((posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg i)]
    rfl

theorem trace_sch (hp : p ∈ Ioc (1 : ℝ) 2) (M : Matrix A B ℂ) :
    (ket M).trace.re ≤ sch p M ^ 2 := by
  have hp0 : 0 < p := by linarith [hp.1]
  have hx (i : B) : singular M i ≤ sch p M := by
    apply (Real.rpow_le_rpow_iff (singular_nonneg M i) (sch_nn p M) hp0).mp
    rw [sch_pow hp0]
    exact Finset.single_le_sum (f := fun i => singular M i ^ p)
      (fun i _ => Real.rpow_nonneg (singular_nonneg M i) _) (Finset.mem_univ i)
  have he (x : ℝ) (h : 0 ≤ x) : x ^ (2:ℝ) = x^p * x^((2:ℝ)-p) := by
    rw [← Real.rpow_add_of_nonneg h hp0.le (sub_nonneg.mpr hp.2),add_sub_cancel]
  rw [trace_mass,Complex.ofReal_re,← Real.rpow_two,he _ (sch_nn p M),sch_pow hp0,mass,mass,
    Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [he _ (singular_nonneg M i)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (singular_nonneg M i) (hx i) (sub_nonneg.mpr hp.2))
      (Real.rpow_nonneg (singular_nonneg M i) _)

theorem cost_trace (hp : p ∈ Ioc (1 : ℝ) 2) {T : Op A B} (h : T.PosSemidef) :
    T.trace.re ≤ cost p T := by
  apply le_cost h
  intro a ha
  clear h
  induction ha with
  | empty => simp
  | pure M => exact trace_sch hp M
  | join _ _ h g => rw [trace_add,Complex.add_re]; exact add_le_add h g
  | weight hw _ h => rw [trace_smul,Complex.real_smul,Complex.re_ofReal_mul]; exact mul_le_mul_of_nonneg_left h hw

variable [DecidableEq I]
abbrev Un (I : Type) [Fintype I] [DecidableEq I] := unitary (Matrix I I ℂ)
def proj (U : Un I) (i : I) := vecMulVec (U.val.col i) (star (U.val.col i))
def spect (U : Un I) (t : I → ℝ) := ∑ i, t i • proj U i

theorem proj_psd (U : Un I) (i : I) : (proj U i).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem proj_sum (U : Un I) : ∑ i, proj U i = 1 := by
  rw [← Unitary.coe_mul_star_self U]
  ext
  simp only [proj,Matrix.sum_apply,vecMulVec_apply,col_apply,Pi.star_apply,mul_apply]
  rfl

theorem spect_eq (U : Un I) (t : I → ℝ) :
    spect U t = U.val * diagonal (fun i => (t i:ℂ)) * star U.val := by
  ext
  simp only [spect,proj,Matrix.sum_apply,vecMulVec_apply,col_apply,Pi.star_apply,
    Matrix.smul_apply,Complex.real_smul,star_eq_conjTranspose]
  rw [mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_diagonal,conjTranspose_apply]
  ring

theorem spect_trace (U : Un I) (t : I → ℝ) : (spect U t).trace.re = ∑ i, t i := by
  rw [spect_eq,trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,trace_diagonal,
    ← Complex.ofReal_sum,Complex.ofReal_re]

theorem spect_self (U : Un I) (t : I → ℝ) : star (spect U t) = spect U t := by
  rw [spect_eq,star_mul,star_mul,star_star,← mul_assoc]
  simp [star_eq_conjTranspose,diagonal_conjTranspose,Pi.star_def]

theorem spect_mul (U : Un I) (t s : I → ℝ) :
    spect U t * spect U s = spect U (fun i => t i * s i) := by
  rw [spect_eq,spect_eq,spect_eq,← mul_assoc,← mul_assoc,mul_assoc _ (star U.val),
    Unitary.coe_star_mul_self,mul_one,mul_assoc U.val (diagonal _) (diagonal _),diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

theorem spect_add (U : Un I) (t s : I → ℝ) :
    spect U t + spect U s = spect U (fun i => t i + s i) := by
  simp only [spect,add_smul,Finset.sum_add_distrib]

theorem resolution {T : Matrix I I ℂ} (h : T.PosSemidef) :
    ∃ (U : Un I) (t : I → ℝ), (∀ i, 0 ≤ t i) ∧ T = spect U t := by
  refine ⟨h.isHermitian.eigenvectorUnitary,h.isHermitian.eigenvalues,h.eigenvalues_nonneg,?_⟩
  rw [spect_eq]
  exact h.isHermitian.spectral_theorem

variable [DecidableEq A] [DecidableEq B]

abbrev Obs (A B : Type) := Op A B →ₗ[ℝ] ℝ
structure Normal (ρ : Obs A B) : Prop where
  pos : ∀ T, T.PosSemidef → 0 ≤ ρ T
  unit : ρ 1 = 1

variable {ρ : Obs A B}

theorem expect_bound (hρ : Normal ρ) {T : Op A B} (ht : T.PosSemidef) :
    ρ T ≤ T.trace.re := by
  obtain ⟨U,t,h,he⟩ := resolution ht
  have hs : ∑ i, ρ (proj U i) = 1 := by rw [← map_sum,proj_sum,hρ.unit]
  rw [he,spect_trace,spect,map_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,smul_eq_mul]
  have hn (j : A × B) (_ : j ∈ Finset.univ) := hρ.pos _ (proj_psd U j)
  exact mul_le_of_le_one_right (h i)
    ((Finset.single_le_sum hn (Finset.mem_univ i)).trans hs.le)

theorem expect_ball (hρ : Normal ρ) (hp : p ∈ Ioc (1 : ℝ) 2) {T : Op A B} (h : Ball p T) :
    ρ T ≤ 1 := (expect_bound hρ h.1).trans ((cost_trace hp h.1).trans h.2)

end Mregs
