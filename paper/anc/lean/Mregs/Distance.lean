import Mregs.Modulus
import Mregs.Physical

/-! Exact signed decomposition at pure-state trace distance. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {R T : Op A B} {S : Op C D} {p : ℝ}

variable {X Y : Op A B} {t : ℝ}

omit [DecidableEq A] [DecidableEq B] in
theorem signed_positive (hX : X.IsHermitian) (ht : 0 < t)
    (h3 : X * X * X = t^2 • X) : (X * X + t • X).PosSemidef := by
  have hp := posSemidef_conjTranspose_mul_self (X * X + t • X)
  rw [conjTranspose_add,conjTranspose_smul,star_trivial,conjTranspose_mul,hX.eq] at hp
  have he : (X * X + t • X) * (X * X + t • X) = (t^2+t^2) • (X * X + t • X) := by
    rw [add_mul,mul_add,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
      ← mul_assoc,← mul_assoc,h3,smul_mul_assoc]
    rw [add_smul (t^2) (t^2)]
    simp only [smul_add,smul_smul,← sq,mul_comm t (t^2)]
    abel
  rw [he] at hp
  have ht' : 0 < t^2 + t^2 := by positivity
  have hh := hp.smul (inv_pos.mpr ht').le
  rwa [inv_smul_smul₀ ht'.ne'] at hh

omit [DecidableEq A] [DecidableEq B] in
theorem signed_part (hX : X.IsHermitian) (ht : 0 < t) (hx : X.trace.re = 0)
    (h2 : (X * X).trace.re = t^2+t^2) (h3 : X * X * X = t^2 • X) :
    State ((t^2+t^2)⁻¹ • (X * X + t • X)) := by
  refine ⟨(signed_positive hX ht h3).smul (by positivity),?_⟩
  rw [trace_smul,trace_add,trace_smul,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.add_re,Complex.re_ofReal_mul,hx,h2,mul_zero,add_zero,inv_mul_cancel₀ (by positivity)]

omit [DecidableEq A] [DecidableEq B] in
theorem cubic_split (h : State X) (g : State Y) (ht : 0 ≤ t)
    (h2 : ((X-Y)*(X-Y)).trace.re = t^2+t^2)
    (h3 : (X-Y)*(X-Y)*(X-Y) = t^2 • (X-Y)) : Split X Y t := by
  have hd := h.ps.isHermitian.sub g.ps.isHermitian
  have hx : (X-Y).trace.re = 0 := by rw [trace_sub,Complex.sub_re,h.tr,g.tr,sub_self]
  rcases ht.eq_or_lt with rfl|ht
  · have hh := posSemidef_conjTranspose_mul_self (X-Y)
    rw [hd.eq] at hh
    have he := hh.trace_eq_zero_iff.mp (by rw [trace_real hh,h2]; simp)
    have hz : (X-Y)ᴴ * (X-Y) = 0 := by rw [hd.eq,he]
    exact ⟨X,X,h,h,by rw [zero_smul]; exact conjTranspose_mul_self_eq_zero.mp hz⟩
  refine ⟨_,_,signed_part hd ht hx h2 h3,signed_part hd.neg ht ?_ ?_ ?_,?_⟩
  · rw [trace_neg,Complex.neg_re,hx,neg_zero]
  · simpa only [neg_mul,mul_neg,neg_neg] using h2
  · simpa only [neg_mul,mul_neg,neg_neg,smul_neg] using congrArg Neg.neg h3
  · simp only [neg_mul,mul_neg,neg_neg,smul_neg,← smul_sub,add_sub_add_left_eq_sub,
      sub_neg_eq_add,← add_smul,smul_smul]
    have he : t * ((t ^ 2 + t ^ 2)⁻¹ * (t+t)) = 1 := by field_simp
    rw [he,one_smul]

omit [DecidableEq A] [DecidableEq B] in
theorem ket_trace (M : Matrix A B ℂ) : (ket M).trace = corr (vec M) (vec M) := by
  rw [ket,trace_vecMulVec,dotProduct_comm,corr]

omit [DecidableEq A] [DecidableEq B] in
theorem ket_idem {M : Matrix A B ℂ} (h : State (ket M)) : ket M * ket M = ket M := by
  have hh := state_trace h
  rw [ket_trace] at hh
  rw [ket,vecMulVec_mul_vecMulVec,← corr,hh,one_smul]

omit [DecidableEq A] [DecidableEq B] in
theorem ket_overlap (M N : Matrix A B ℂ) :
    (ket M * ket N).trace.re = ‖corr (vec M) (vec N)‖^2 ∧
    ket M * ket N * ket M = (‖corr (vec M) (vec N)‖^2 : ℝ) • ket M := by
  let a := corr (vec M) (vec N)
  have he : corr (vec N) (vec M) = star a := (corr_flip _ _).symm
  have ha : a * star a = (‖a‖^2 : ℝ) := by rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  constructor
  · rw [ket,ket,vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_comm,smul_dotProduct,
      ← corr,← corr,he,smul_eq_mul,show corr (vec M) (vec N) = a from rfl,ha,Complex.ofReal_re]
  · rw [ket,ket,vecMulVec_mul_vecMulVec,vecMulVec_mul_vecMulVec,smul_dotProduct,← corr,← corr,he,
      smul_eq_mul,show corr (vec M) (vec N) = a from rfl,ha]
    ext
    simp only [vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Matrix.smul_apply,Complex.real_smul]
    ring


def pureDist (M N : Matrix A B ℂ) := √(1-‖corr (vec M) (vec N)‖^2)

omit [DecidableEq A] [DecidableEq B] in
theorem pure_moments {M N : Matrix A B ℂ} (hM : State (ket M)) (hN : State (ket N)) :
    (pureDist M N)^2 = 1-‖corr (vec M) (vec N)‖^2 ∧
    ((ket M-ket N)*(ket M-ket N)).trace.re = (pureDist M N)^2 + (pureDist M N)^2 ∧
    (ket M-ket N)*(ket M-ket N)*(ket M-ket N) = (pureDist M N)^2 • (ket M-ket N) := by
  let X := ket M
  let Y := ket N
  let f := ‖corr (vec M) (vec N)‖^2
  have hx : X*X = X := ket_idem hM
  have hy : Y*Y = Y := ket_idem hN
  have hxy : X*Y*X = f • X := (ket_overlap M N).2
  have hf : ‖corr (vec N) (vec M)‖^2 = f := by rw [← corr_flip,norm_star]
  have hyx : Y*X*Y = f • Y := by rw [← hf]; exact (ket_overlap N M).2
  have ht : (X*Y).trace.re = f := (ket_overlap M N).1
  have h2 : ((X-Y)*(X-Y)).trace.re = (1-f)+(1-f) := by
    rw [sub_mul,mul_sub,mul_sub,hx,hy,trace_sub,trace_sub,trace_sub,trace_mul_comm Y,
      Complex.sub_re,Complex.sub_re,Complex.sub_re,ht,show X.trace.re=1 from hM.tr,
      show Y.trace.re=1 from hN.tr]
    ring
  have hd := hM.ps.isHermitian.sub hN.ps.isHermitian
  have hp := posSemidef_conjTranspose_mul_self (X-Y)
  rw [show (X-Y)ᴴ = X-Y from hd.eq] at hp
  have h0 : 0 ≤ 1-f := by linarith only [h2,(Complex.nonneg_iff.mp hp.trace_nonneg).1]
  have he : (pureDist M N)^2 = 1-f := Real.sq_sqrt h0
  refine ⟨he,by rw [he]; exact h2,?_⟩
  rw [he]
  change (X-Y)*(X-Y)*(X-Y) = (1-f) • (X-Y)
  rw [show (X-Y)*(X-Y)=X-X*Y-(Y*X-Y) by rw [sub_mul,mul_sub,mul_sub,hx,hy],
    sub_mul,sub_mul,sub_mul,mul_sub,mul_sub,mul_sub,mul_sub,
    hx,hy,hxy,hyx,mul_assoc X Y Y,hy,mul_assoc Y X X,hx,sub_smul,one_smul,smul_sub]
  abel

omit [DecidableEq A] [DecidableEq B] in
theorem pure_distance_split {M N : Matrix A B ℂ} (hM : State (ket M)) (hN : State (ket N)) :
    (pureDist M N)^2 = 1-‖corr (vec M) (vec N)‖^2 ∧ Split (ket M) (ket N) (pureDist M N) := by
  obtain ⟨he,h2,h3⟩ := pure_moments hM hN
  exact ⟨he,cubic_split hM hN (Real.sqrt_nonneg _) h2 h3⟩

def lastK (A : Type) [DecidableEq A] (i : B) : Matrix A (A × B) ℂ :=
  .of fun a j => if (a,i) = j then 1 else 0

theorem last_complete : Complete (lastK (B := B) A) := by
  unfold Complete
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [Matrix.sum_apply,mul_apply,conjTranspose_apply,lastK,Matrix.one_apply,ite_and]
  split_ifs <;> simp_all

def reduceLast (T : Op (A × B) C) := ∑ i : C, pushOp (lastK (A × B) i) T

theorem reduce_pure (ψ : Triple A B C) : reduceLast (ket ψ) = reduced ψ := by
  ext
  simp [reduceLast,push_apply,mul_apply,lastK,ket,vec,vecMulVec_apply,Matrix.sum_apply,
    conjTranspose_apply,apply_ite (starRingEnd ℂ),reduced]

theorem whole_state {ψ : Triple A B C} (h : unitVec ψ) : State (ket ψ) := by
  refine ⟨ket_ps _,?_⟩
  have ht := push_trace (last_complete (A := A × B) (B := C)) (ket ψ)
  rw [← trace_sum,← reduceLast,reduce_pure] at ht
  rw [← ht]
  exact h

theorem split_last {M N : Op (A × B) C} (h : Split M N t) :
    Split (reduceLast M) (reduceLast N) t := by
  obtain ⟨P,Q,hp,hq,he⟩ := h
  refine ⟨_,_,sum_state last_complete hp,sum_state last_complete hq,?_⟩
  simp only [reduceLast,← Finset.sum_sub_distrib,← map_sub,he,Finset.smul_sum,push_scale]

theorem marginal_split {ψ φ : Triple A B C} (h : unitVec ψ) (g : unitVec φ) :
    Split (reduced ψ) (reduced φ) (pureDist ψ φ) := by
  rw [← reduce_pure,← reduce_pure]
  exact split_last (pure_distance_split (whole_state h) (whole_state g)).2


variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E]

omit [DecidableEq C] [DecidableEq A] [DecidableEq B] in
theorem pure_state {ψ : Triple A B C} (hψ : unitVec ψ) : State (reduced ψ) := ⟨reduced_psd _,hψ⟩

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] in
theorem unit_product {ψ : Triple A B C} {Y : Triple D E F} (hψ : unitVec ψ) (hY : unitVec Y) :
    unitVec (productVec ψ Y) := by
  rw [unitVec,reduced_product]
  exact (state_product (pure_state hψ) (pure_state hY)).tr

/-- Lemma 3.2 with the single mixing penalty and dimension of AB. -/
theorem pure_modulus (hp : p ∈ Ioc (1:ℝ) 2) {ψ φ : Triple A B C} {Y : Triple D E F}
    (h : unitVec ψ) (g : unitVec φ) (hY : unitVec Y) :
    |(pureCost p (productVec ψ Y) - pureCost p Y) -
      (pureCost p (productVec φ Y) - pureCost p Y)| ≤
      penalty (bits (Fintype.card (A × B))) (pureDist ψ φ) := by
  unfold pureCost
  rw [reduced_product,reduced_product]
  exact inc_modulus hp (pure_state h) (pure_state g) (pure_state hY) (Real.sqrt_nonneg _)
    (marginal_split h g)

end Mregs
