import Mregs.Profile

/-! Singular decompositions and a variational characterization valid for
arbitrary finite rectangular coefficient matrices, including a zero kernel. -/
noncomputable section
open Matrix Real
open scoped Matrix ComplexOrder
namespace Mregs

variable {A B C I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype J]

def corr (x y : A → ℂ) : ℂ := star x ⬝ᵥ y
def len2 (x : A → ℂ) : ℝ := ∑ a, ‖x a‖^2

theorem corr_self (x : A → ℂ) : corr x x = (len2 x : ℂ) := by
  simp only [corr,len2,dotProduct,Pi.star_apply,Complex.ofReal_sum,
    Complex.sq_norm,Complex.normSq_eq_conj_mul_self,Complex.star_def]

theorem len2_nonneg (x : A → ℂ) : 0 ≤ len2 x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem corr_zero (x : A → ℂ) (h : corr x x = 0) : x = 0 := by
  rw [corr_self,Complex.ofReal_eq_zero] at h
  funext i
  have hh : ‖x i‖^2 ≤ len2 x :=
    Finset.single_le_sum (f := fun i => ‖x i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  apply norm_eq_zero.mp
  change ‖x i‖ = 0
  nlinarith

theorem corr_flip (x y : A → ℂ) : star (corr x y) = corr y x := by
  simp only [corr,dotProduct,star_sum,star_mul,Pi.star_apply,star_star]

theorem corr_scale (x y : A → ℂ) (a b : ℂ) :
    corr (a • x) (b • y) = star a * b * corr x y := by
  rw [corr,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
  rfl

theorem corr_sum (x : A → ℂ) (y : I → A → ℂ) (a : I → ℂ) :
    corr x (∑ i, a i • y i) = ∑ i, a i * corr x (y i) := by
  simp only [corr,dotProduct_sum,dotProduct_smul,smul_eq_mul]

structure Frame (u : I → A → ℂ) : Prop where
  orth : ∀ i j, i ≠ j → corr (u i) (u j) = 0
  norm : ∀ i, corr (u i) (u i) = 0 ∨ corr (u i) (u i) = 1

omit [Fintype I] in
theorem frame_size {u : I → A → ℂ} (hu : Frame u) (i : I) : len2 (u i) ≤ 1 := by
  have hh := hu.norm i
  simp only [corr_self, Complex.ofReal_eq_zero,Complex.ofReal_eq_one] at hh
  rcases hh with h|h <;> linarith

theorem bessel {u : I → A → ℂ} (hu : Frame u) (x : A → ℂ) :
    ∑ i, ‖corr (u i) x‖^2 ≤ len2 x := by
  let w := ∑ i, corr (u i) x • u i
  have hproj (i : I) : corr (u i) w = corr (u i) x := by
    unfold w
    rw [corr_sum,Finset.sum_eq_single i]
    · rcases hu.norm i with h|h
      · simp [corr_zero _ h,corr]
      · rw [h,mul_one]
    · exact fun j _ h => by rw [hu.orth i j h.symm,mul_zero]
    · simp
  have hx : corr x w = ((∑ i, ‖corr (u i) x‖^2 : ℝ) : ℂ) := by
    unfold w
    rw [corr_sum,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← corr_flip (u i),Complex.star_def,Complex.mul_conj,Complex.sq_norm]
  have hw : corr w w = corr x w := by
    change corr w (∑ i, corr (u i) x • u i) = _
    rw [corr_sum]
    conv => rhs; unfold w; rw [corr_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← corr_flip (u i) w,hproj,corr_flip]
  have hrev : corr w x = corr x w := by rw [← corr_flip x w,hx,Complex.star_def,Complex.conj_ofReal]
  have hh : corr (x-w) (x-w) = corr x x - corr x w := by
    have he : corr (x-w) (x-w) = corr x x - corr x w - (corr w x - corr w w) := by
      simp only [corr,star_sub,sub_dotProduct,dotProduct_sub]
      ring
    rw [he,hrev,hw,sub_self,sub_zero]
  rw [corr_self,corr_self,hx,← Complex.ofReal_sub,Complex.ofReal_inj] at hh
  linarith [len2_nonneg (x-w)]

theorem frame_unitary [DecidableEq A] (U : unitary (Matrix A A ℂ)) :
    Frame (fun i => (U.val).col i) := by
  have h (i j : A) : corr (U.val.col i) (U.val.col j) = (1 : Matrix A A ℂ) i j := by
    rw [← Unitary.coe_star_mul_self U]
    rfl
  constructor
  · intro i j hij; rw [h,one_apply,ite_eq_right hij]
  · intro i; right; rw [h,one_apply,ite_eq_left rfl]

def amplitude (M : Matrix A B ℂ) (x : A → ℂ) (y : B → ℂ) := corr x (M *ᵥ y)

/-- A singular expansion, allowing zero columns for null directions. -/
structure Expansion (M : Matrix A B ℂ) (s : I → ℝ) (u : I → A → ℂ) (v : I → B → ℂ) : Prop where
  pos : ∀ i, 0 ≤ s i
  left : Frame u
  right : Frame v
  matchAmp : ∀ i, amplitude M (u i) (v i) = (s i : ℂ)
  reconstruct : ∀ x, M *ᵥ x = ∑ i, ((s i : ℂ) * corr (v i) x) • u i

open Classical in
def singular (M : Matrix A B ℂ) (i : B) : ℝ :=
  √((posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i)

theorem singular_nonneg (M : Matrix A B ℂ) (i : B) : 0 ≤ singular M i := Real.sqrt_nonneg _

theorem corr_image (M : Matrix A B ℂ) (x y : B → ℂ) :
    corr (M *ᵥ x) (M *ᵥ y) = corr x ((Mᴴ * M) *ᵥ y) := by
  rw [corr,star_mulVec,← dotProduct_mulVec,mulVec_mulVec]
  rfl

theorem exists_expansion (M : Matrix A B ℂ) :
    ∃ (u : B → A → ℂ) (v : B → B → ℂ), Expansion M (singular M) u v := by
  classical
  let h := (posSemidef_conjTranspose_mul_self M).isHermitian
  let V := h.eigenvectorUnitary
  let v := fun i => V.val.col i
  let s := singular M
  let u := fun i => ((s i : ℂ)⁻¹) • (M *ᵥ v i)
  have hv : Frame v := frame_unitary V
  have ev (j : B) : (Mᴴ * M) *ᵥ v j = ((s j : ℂ)^2) • v j := by
    have he : s j ^ 2 = h.eigenvalues j := Real.sq_sqrt
      ((posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg j)
    rw [← Complex.ofReal_pow,he]
    unfold v V
    rw [h.eigenvectorUnitary_col_eq, h.mulVec_eigenvectorBasis]
    rfl
  have hGram (i j : B) :
      corr (M *ᵥ v i) (M *ᵥ v j) = (s j : ℂ)^2 * corr (v i) (v j) := by
    rw [corr_image,ev,corr,corr,dotProduct_smul,smul_eq_mul]
  have hv1 (i : B) : corr (v i) (v i) = 1 := by
    have hh : corr (v i) (v i) = (star V.val * V.val) i i := rfl
    rw [hh,Unitary.coe_star_mul_self,one_apply,ite_eq_left rfl]
  have hu : Frame u := by
    constructor
    · intro i j hij
      unfold u
      rw [corr_scale,hGram,hv.orth i j hij,mul_zero,mul_zero]
    · intro i
      unfold u
      rw [corr_scale,hGram,hv1,mul_one,star_inv₀,Complex.star_def,Complex.conj_ofReal]
      by_cases hz : (s i : ℂ) = 0
      · left; simp [hz]
      · right; field_simp
  have hu' (i : B) : (s i : ℂ) • u i = M *ᵥ v i := by
    by_cases hz : (s i : ℂ) = 0
    · rw [hz,zero_smul]
      exact (corr_zero _ (by rw [hGram,hz]; simp)).symm
    · exact smul_inv_smul₀ hz _
  refine ⟨u,v,singular_nonneg M,hu,hv,?_,?_⟩
  · intro i
    change corr (u i) (M *ᵥ v i) = (s i : ℂ)
    unfold u
    rw [corr,star_smul,smul_dotProduct,smul_eq_mul,star_inv₀,Complex.star_def,
      Complex.conj_ofReal,← corr,hGram,hv1]
    by_cases hz : (s i : ℂ) = 0
    · simp [hz]
    · field_simp
  · intro x
    have hx : x = ∑ i, corr (v i) x • v i := by
      conv => lhs; rw [← Matrix.one_mulVec x,← Unitary.coe_mul_star_self V,← mulVec_mulVec]
      funext j
      simp only [mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    conv => lhs; rw [hx,Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_smul,← hu',smul_smul,mul_comm]


def mass (p : ℝ) (M : Matrix A B ℂ) := ∑ j, singular M j ^ p
def sch (p : ℝ) (M : Matrix A B ℂ) := (mass p M) ^ (1/p)

theorem mass_nn (p : ℝ) (M : Matrix A B ℂ) : 0 ≤ mass p M :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (singular_nonneg M i) _

theorem sch_nn (p : ℝ) (M : Matrix A B ℂ) : 0 ≤ sch p M :=
  Real.rpow_nonneg (mass_nn p M) _

theorem sch_pow {p : ℝ} (hp : 0 < p) (M : Matrix A B ℂ) : sch p M ^ p = mass p M := by
  rw [sch,← Real.rpow_mul (mass_nn p M),one_div,inv_mul_cancel₀ hp.ne',Real.rpow_one]

theorem bessel_right {u : I → A → ℂ} (hu : Frame u) (x : A → ℂ) :
    ∑ i, ‖corr x (u i)‖^2 ≤ len2 x := by
  have hh (i : I) : ‖corr x (u i)‖ = ‖corr (u i) x‖ := by
    rw [← corr_flip,Complex.star_def,Complex.norm_conj]
  simpa only [hh] using bessel hu x

theorem weighted_power {p : ℝ} (hp : 1 ≤ p) {w s : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 ≤ s i) (ht : ∑ i, w i ≤ 1) :
    (∑ i, w i * s i)^p ≤ ∑ i, w i * s i ^ p := by
  have hp0 := lt_of_lt_of_le zero_lt_one hp
  have h := (convexOn_rpow hp).map_add_sum_le (t := Finset.univ)
    (w := w) (p := s) (v := 1 - ∑ i, w i) (q := (0:ℝ))
    (fun i _ => hw i) (sub_add_cancel _ _) (fun i _ => hs i) (sub_nonneg.mpr ht)  (show (0:ℝ) ≤ 0 from le_rfl)
  simpa only [smul_eq_mul, mul_zero,zero_add,Real.zero_rpow hp0.ne'] using h

variable {p : ℝ} {M : Matrix A B ℂ} {s : J → ℝ} {u : J → A → ℂ} {v : J → B → ℂ}

theorem frame_test (hp : 1 ≤ p) (hM : Expansion M s u v)
    {x : I → A → ℂ} {y : I → B → ℂ} (hx : Frame x) (hy : Frame y) :
    ∑ i, ‖amplitude M (x i) (y i)‖^p ≤ ∑ j, s j ^ p := by
  let w (i : I) (j : J) := (‖corr (x i) (u j)‖^2 + ‖corr (v j) (y i)‖^2) / 2
  have hw (i j) : 0 ≤ w i j := by unfold w; positivity
  have hr (i : I) : ∑ j, w i j ≤ 1 := by
    unfold w
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    linarith [(bessel_right hM.left (x i)).trans (frame_size hx i),
      (bessel hM.right (y i)).trans (frame_size hy i)]
  have hc (j : J) : ∑ i, w i j ≤ 1 := by
    unfold w
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    linarith [(bessel hx (u j)).trans (frame_size hM.left j),
      (bessel_right hy (v j)).trans (frame_size hM.right j)]
  have ha (i : I) : ‖amplitude M (x i) (y i)‖ ≤ ∑ j, w i j * s j := by
    rw [amplitude,hM.reconstruct,corr_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hM.pos j)]
    unfold w
    linarith only [mul_nonneg (hM.pos j)
      (sq_nonneg (‖corr (x i) (u j)‖ - ‖corr (v j) (y i)‖))]
  calc
    _ ≤ ∑ i, ∑ j, w i j * s j ^ p :=
      Finset.sum_le_sum fun i _ =>
        (Real.rpow_le_rpow (norm_nonneg _) (ha i) (by linarith)).trans
          (weighted_power hp (hw i) hM.pos (hr i))
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (hM.pos j) p) (hc j)

theorem test_mass (hp : 1 ≤ p) (M : Matrix A B ℂ)
    {x : I → A → ℂ} {y : I → B → ℂ} (hx : Frame x) (hy : Frame y) :
    ∑ i, ‖amplitude M (x i) (y i)‖^p ≤ mass p M := by
  obtain ⟨_,_,h⟩ := exists_expansion M
  exact frame_test hp h hx hy

theorem mass_expansion (hp : 1 ≤ p) (hM : Expansion M s u v) :
    mass p M = ∑ j, s j ^ p := by
  obtain ⟨_,_,h⟩ := exists_expansion M
  apply le_antisymm
  · simpa only [h.matchAmp,Complex.norm_real,Real.norm_of_nonneg (singular_nonneg M _),mass]
      using frame_test hp hM h.left h.right
  · simpa only [hM.matchAmp,Complex.norm_real,Real.norm_of_nonneg (hM.pos _)]
      using test_mass hp M hM.left hM.right

theorem test_sch (hp : 1 ≤ p) (M : Matrix A B ℂ)
    {x : I → A → ℂ} {y : I → B → ℂ} (hx : Frame x) (hy : Frame y) :
    (∑ i, ‖amplitude M (x i) (y i)‖^p) ^ (1/p) ≤ sch p M :=
  Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity)
    (test_mass hp M hx hy) (div_nonneg zero_le_one (by linarith))

theorem sch_mix (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (M N : Matrix A B ℂ) :
    sch p ((a:ℂ) • M + (b:ℂ) • N) ≤ a * sch p M + b * sch p N := by
  let L := (a:ℂ) • M + (b:ℂ) • N
  obtain ⟨x,y,h⟩ := exists_expansion L
  let f (i : B) := ‖amplitude M (x i) (y i)‖
  let g (i : B) := ‖amplitude N (x i) (y i)‖
  have hp0 : 0 < p := by linarith
  have hh (i : B) : singular L i ≤ a * f i + b * g i := by
    have he : amplitude L (x i) (y i) =
        (a:ℂ) * amplitude M (x i) (y i) + (b:ℂ) * amplitude N (x i) (y i) := by
      simp only [L,amplitude,corr,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,
        dotProduct_smul,smul_eq_mul]
    rw [h.matchAmp] at he
    have hh := norm_add_le ((a:ℂ)*amplitude M (x i) (y i)) ((b:ℂ)*amplitude N (x i) (y i))
    rw [← he,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (singular_nonneg L i),Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] at hh
    exact hh
  have ff (i : B) : 0 ≤ f i := norm_nonneg _
  have gg (i : B) : 0 ≤ g i := norm_nonneg _
  have hscale (c : ℝ) (hc : 0 ≤ c) (r : B → ℝ) (hr : ∀ i, 0 ≤ r i) :
      (∑ i, (c * r i) ^ p) ^ (1/p) = c * (∑ i, r i ^ p) ^ (1/p) := by
    simp only [Real.mul_rpow hc (hr _),← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg hc _) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hr i) _),
      ← Real.rpow_mul hc,mul_one_div_cancel hp0.ne',Real.rpow_one]
  change (∑ i, singular L i ^ p) ^ (1/p) ≤ _
  refine le_trans (Real.rpow_le_rpow (mass_nn p L)
    (Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow (singular_nonneg L i) (hh i) hp0.le))
    (by positivity)) ?_
  apply (Real.Lp_add_le_of_nonneg Finset.univ hp
    (fun i _ => mul_nonneg ha (ff i)) (fun i _ => mul_nonneg hb (gg i))).trans
  rw [hscale a ha f ff,hscale b hb g gg]
  exact add_le_add (mul_le_mul_of_nonneg_left (test_sch hp M h.left h.right) ha)
    (mul_le_mul_of_nonneg_left (test_sch hp N h.left h.right) hb)

end Mregs
