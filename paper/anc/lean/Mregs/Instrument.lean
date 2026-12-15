import Mregs.Entropy

/-! Diagonal comparison and the reverse triangle inequality at p/2. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype J]
  {p q : ℝ}

omit [Fintype I] in
theorem lp_sum (hp : 1 ≤ p) (f : I → J → ℝ) (hf : ∀ i j, 0 ≤ f i j) (s : Finset I) :
    (∑ j, (∑ i ∈ s, f i j)^p) ^ (1 / p) ≤ ∑ i ∈ s, (∑ j, (f i j)^p) ^ (1/p) := by
  classical
  have hp0 : 0 < p := by linarith
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne',Real.zero_rpow (by positivity : p⁻¹ ≠ 0)]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (Real.Lp_add_le_of_nonneg _ hp (fun j _ => hf i j)
      (fun j _ => Finset.sum_nonneg fun k _ => hf k j)).trans (add_le_add le_rfl ih)

theorem reverse_sum (hq : q ∈ Ioc (0:ℝ) 1) (z : I → J → ℝ) (hz : ∀ i j, 0 ≤ z i j) :
    ∑ j, (∑ i, z i j ^ q) ^ (1/q) ≤ (∑ i, (∑ j, z i j)^q) ^ (1/q) := by
  have h0 := hq.1
  have hh := lp_sum ((one_le_div h0).mpr hq.2) (fun i j => z i j ^ q)
    (fun i j => Real.rpow_nonneg (hz i j) _) Finset.univ
  have he (i j) : (z i j ^ q) ^ (1/q) = z i j := by
    rw [← Real.rpow_mul (hz i j),mul_one_div_cancel h0.ne',Real.rpow_one]
  simp only [he] at hh
  simp only [one_div,inv_inv] at hh
  have hx : 0 ≤ ∑ j, (∑ i, z i j ^ q) ^ q⁻¹ := Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hz j i) _) _
  have hm := Real.rpow_le_rpow (Real.rpow_nonneg hx q) hh (show 0 ≤ q⁻¹ by positivity)
  rw [← Real.rpow_mul hx,mul_inv_cancel₀ h0.ne',Real.rpow_one] at hm
  simpa only [one_div] using hm

theorem parseval [DecidableEq B] (V : Un B) (x : B → ℂ) :
    ∑ i, ‖corr (V.val.col i) x‖^2 = len2 x := by
  have he : corr (star V.val *ᵥ x) (star V.val *ᵥ x) = corr x x := by
    rw [corr_image,← star_eq_conjTranspose,star_star,(show V.val * star V.val = 1 from Unitary.coe_mul_star_self V),one_mulVec]
  rw [corr_self,corr_self,Complex.ofReal_inj] at he
  exact he

theorem column_expansion [DecidableEq B] (M : Matrix A B ℂ) (x : B → ℂ) :
    len2 (M *ᵥ x) = ∑ i, ‖corr ((posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary.val.col i) x‖^2 *
      (singular M i ^ 2) := by
  let h := (posSemidef_conjTranspose_mul_self M).isHermitian
  let U := h.eigenvectorUnitary
  have he : Mᴴ * M = spect U h.eigenvalues := by rw [spect_eq]; exact h.spectral_theorem
  apply Complex.ofReal_injective
  rw [← corr_self,corr_image]
  conv => lhs; rw [he]
  rw [spect,Matrix.sum_mulVec,corr,dotProduct_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hs : singular M i ^ 2 = h.eigenvalues i := by
    unfold singular h
    convert Real.sq_sqrt ((posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg i) using 1
    congr! 4
  rw [hs,Matrix.smul_mulVec,dotProduct_smul,proj,vecMulVec_mulVec,dotProduct_smul]
  change h.eigenvalues i • ((corr x (U.val.col i)) * (corr (U.val.col i) x)) = _
  rw [← corr_flip (U.val.col i) x,Complex.star_def,Complex.real_smul,Complex.ofReal_mul,
    Complex.sq_norm,Complex.normSq_eq_conj_mul_self,mul_comm]

theorem column_mass [DecidableEq B] (hp : p ∈ Ioc (1:ℝ) 2) (M : Matrix A B ℂ) (V : Un B) :
    mass p M ≤ ∑ i, len2 (M *ᵥ V.val.col i) ^ (p / 2) := by
  let U := (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary
  let w (i j : B) := ‖corr (U.val.col i) (V.val.col j)‖^2
  have h1 (W : Un B) (i) : len2 (W.val.col i) = 1 := by
    have hh : corr (W.val.col i) (W.val.col i) = (star W.val * W.val) i i := rfl
    rw [corr_self,Unitary.coe_star_mul_self,one_apply,ite_eq_left rfl,Complex.ofReal_eq_one] at hh
    exact hh
  have hw (i j) : 0 ≤ w i j := sq_nonneg _
  have hw1 (j) : ∑ i, w i j = 1 := (parseval U (V.val.col j)).trans (h1 V j)
  have hw2 (i) : ∑ j, w i j = 1 := by
    have he (j) : w i j = ‖corr (V.val.col j) (U.val.col i)‖^2 := by
      unfold w
      rw [← corr_flip,Complex.star_def,Complex.norm_conj]
    simp only [he,parseval,h1]
  have hb (i) : (singular M i ^ 2) ^ (p / 2) = singular M i ^ p := by
    rw [← Real.rpow_natCast_mul (singular_nonneg M i)]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hj (j : B) : ∑ i, w i j * singular M i ^ p ≤ len2 (M *ᵥ V.val.col j) ^ (p / 2) := by
    rw [column_expansion]
    have hc := (Real.concaveOn_rpow (by linarith [hp.1] : 0 ≤ p/2) (by linarith [hp.2])).le_map_sum
      (t := Finset.univ) (w := fun i => w i j) (p := fun i => singular M i ^ 2)
      (fun i _ => hw i j) (hw1 j) (fun i _ => sq_nonneg (singular M i))
    simp only [smul_eq_mul,hb] at hc
    exact hc
  have hz := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  rw [Finset.sum_comm] at hz
  simpa only [← Finset.sum_mul,hw2,one_mul,mass] using hz


theorem exact_columns [DecidableEq B] (p : ℝ) (M : Matrix A B ℂ) :
    ∃ V : Un B, mass p M = ∑ i, len2 (M *ᵥ V.val.col i) ^ (p/2) := by
  let U := (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary
  refine ⟨U,Finset.sum_congr rfl ?_⟩
  intro i _
  rw [column_expansion,Finset.sum_eq_single i]
  · have hh : corr (U.val.col i) (U.val.col i) = (star U.val * U.val) i i := rfl
    rw [Unitary.coe_star_mul_self,Matrix.one_apply,ite_eq_left rfl] at hh
    change singular M i ^ p = (‖corr (U.val.col i) (U.val.col i)‖ ^ 2 * singular M i ^ 2) ^ (p/2)
    rw [hh,norm_one,one_pow,one_mul,← Real.rpow_natCast_mul (singular_nonneg M i)]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  · intro j _ hj
    have h := (frame_unitary U).orth j i hj
    change ‖corr (U.val.col j) (U.val.col i)‖ ^ 2 * singular M j ^ 2 = 0
    simp [h]
  · simp

def Complete [DecidableEq A] (V : J → Matrix C A ℂ) : Prop := ∑ j, (V j)ᴴ * V j = 1

theorem length_total [DecidableEq A] {V : J → Matrix C A ℂ} (hV : Complete V) (x : A → ℂ) :
    ∑ j, len2 (V j *ᵥ x) = len2 x := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← corr_self,corr_image]
  simp only [corr,← dotProduct_sum,
    ← Matrix.sum_mulVec,show ∑ j, (V j)ᴴ * V j = 1 from hV,one_mulVec]

theorem sch_kraus [DecidableEq A] {V : J → Matrix C A ℂ} (hV : Complete V)
    (hp : p ∈ Ioc (1:ℝ) 2) (M : Matrix A B ℂ) :
    ∑ j, sch p (V j * M)^2 ≤ sch p M ^ 2 := by
  classical
  obtain ⟨U,hU⟩ := exact_columns p M
  have h0 : 0 < p := by linarith [hp.1]
  have he (N : Matrix C B ℂ) : sch p N ^ 2 = mass p N ^ (1 / (p/2)) := by
    rw [sch,← Real.rpow_mul_natCast (mass_nn _ _)]
    congr 1
    push_cast; ring
  let z (i : B) (j : J) := len2 (V j *ᵥ (M *ᵥ U.val.col i))
  have hq : p/2 ∈ Ioc (0:ℝ) 1 := ⟨by positivity,by linarith [hp.2]⟩
  have hh := reverse_sum hq z (fun _ _ => len2_nonneg _)
  have hc (i : B) : ∑ j, z i j = len2 (M *ᵥ U.val.col i) := length_total hV _
  simp only [hc,← hU] at hh
  refine (Finset.sum_le_sum (s := Finset.univ) ?_).trans (hh.trans_eq ?_)
  · intro j _
    rw [he]
    apply Real.rpow_le_rpow (mass_nn _ _) _ (by positivity)
    simpa only [z,Matrix.mulVec_mulVec] using column_mass hp (V j * M) U
  · rw [sch,← Real.rpow_mul_natCast (mass_nn _ _)]
    congr 1
    push_cast; ring

omit [Fintype I] in
theorem frame_star {u : I → A → ℂ} (hu : Frame u) : Frame (fun i => star (u i)) := by
  have he (i j) : corr (star (u i)) (star (u j)) = corr (u j) (u i) := by
    rw [corr,star_star,dotProduct_comm]; rfl
  exact ⟨fun i j h => by rw [he,hu.orth _ _ h.symm],fun i => by rw [he]; exact hu.norm i⟩

theorem sch_transpose (hp : 1 ≤ p) (M : Matrix A B ℂ) : sch p Mᵀ = sch p M := by
  obtain ⟨u,v,h⟩ := exists_expansion M
  have he : Expansion Mᵀ (singular M) (fun i => star (v i)) (fun i => star (u i)) := by
    refine ⟨h.pos,frame_star h.right,frame_star h.left,?_,?_⟩
    · intro i
      rw [amplitude,corr,star_star,dotProduct_transpose_mulVec,← corr,← amplitude,h.matchAmp]
    · apply reconstruct_of_entries
      intro i j
      rw [transpose_apply,expansion_entry h]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.star_apply,star_star]; ring
  rw [sch,mass_expansion hp he]
  rfl

end Mregs
