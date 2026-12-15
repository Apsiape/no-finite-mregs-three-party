import Mregs.Jensen

/-! Identification at the Hilbert–Schmidt endpoint. The endpoint is only used
to subtract von Neumann entropy from the cross-entropy in (7). -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {D T : Op A B} {p d : ℝ}

omit [DecidableEq A] [DecidableEq B] in
theorem paid_two {a : ℝ} (h : Paid 2 T a) : T.trace.re = a := by
  induction h with
  | empty => simp
  | pure M =>
    rw [trace_mass,Complex.ofReal_re,← Real.rpow_two,sch_pow (by norm_num : (0:ℝ) < 2)]
  | join _ _ h g => rw [trace_add,Complex.add_re,h,g]
  | weight _ _ h => rw [trace_smul,Complex.real_smul,Complex.re_ofReal_mul,h]

omit [DecidableEq A] [DecidableEq B] in
theorem cost_two (h : T.PosSemidef) : cost 2 T = T.trace.re := by
  obtain ⟨_,ha⟩ := paid_exists 2 h
  exact le_antisymm ((cost_le ha).trans (paid_two ha).ge) (le_cost h fun _ hb => (paid_two hb).le)

def expect (D : Op A B) : Obs A B where
  toFun T := (D * T).trace.re
  map_add' T U := by rw [mul_add,trace_add,Complex.add_re]
  map_smul' a T := by rw [mul_smul_comm,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]; rfl

theorem expect_pos (hD : D.PosSemidef) (hT : T.PosSemidef) : 0 ≤ expect D T := by
  classical
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT.nonneg
  change 0 ≤ (D*T).trace.re
  rw [hR,← mul_assoc,trace_mul_cycle,star_eq_conjTranspose]
  exact (Complex.nonneg_iff.mp (hD.mul_mul_conjTranspose_same R).trace_nonneg).1

theorem expect_normal (hD : D.PosSemidef) (ht : D.trace.re = 1) : Normal (expect D) := by
  refine ⟨fun _ h => expect_pos hD h,?_⟩
  change (D * 1).trace.re = _
  rwa [mul_one]

variable (U : Un (A × B)) (t : A × B → ℝ)

theorem proj_trace (i : A × B) : (proj U i).trace.re = 1 := by
  have hh : corr (U.val.col i) (U.val.col i) = (star U.val * U.val) i i := rfl
  rw [Unitary.coe_star_mul_self,one_apply,ite_eq_left rfl] at hh
  rw [proj,trace_vecMulVec,dotProduct_comm,← corr,hh,Complex.one_re]

theorem proj_normal (i : A × B) : Normal (expect (proj U i)) :=
  expect_normal (proj_psd U i) (proj_trace U i)

theorem expect_spect (T : Op A B) :
    expect (spect U t) T = ∑ i, t i * expect (proj U i) T := by
  change (spect U t * T).trace.re = _
  simp only [spect,Finset.sum_mul,smul_mul_assoc,trace_sum,trace_smul,Complex.real_smul,
    Complex.re_sum,Complex.re_ofReal_mul,expect,LinearMap.coe_mk,AddHom.coe_mk]

theorem sum_proj_expect (T : Op A B) : ∑ i, expect (proj U i) T = T.trace.re := by
  have hh := expect_spect U (fun _ => 1) T
  simp only [spect,one_smul,proj_sum,one_mul] at hh
  rw [← hh]
  change ((1 : Op A B)*T).trace.re = _
  rw [one_mul]

theorem spect_probs (i : A × B) : expect (spect U t) (proj U i) = t i := by
  rw [expect_spect,Finset.sum_eq_single i]
  · have hh : (proj U i) * (proj U i) = proj U i := by
      have he : corr (U.val.col i) (U.val.col i) = (star U.val * U.val) i i := rfl
      rw [Unitary.coe_star_mul_self,one_apply,ite_eq_left rfl] at he
      rw [proj,vecMulVec_mul_vecMulVec,← corr,he,one_smul]
    change t i * (proj U i * proj U i).trace.re = _
    rw [hh,proj_trace,mul_one]
  · intro j _ hj
    have hh : proj U j * proj U i = 0 := by
      rw [proj,proj,vecMulVec_mul_vecMulVec,← corr,(frame_unitary U).orth _ _ hj,zero_smul,vecMulVec_zero]
    change t j * (proj U j * proj U i).trace.re = _
    simp [hh]
  · simp


theorem tangent_log {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hz : y = 0 → x*w = 0) :
    (x*w)*log y ≤ (x*log x)*w + y*w - x*w := by
  rcases hx.eq_or_lt with he|hx
  · simp [← he]; exact mul_nonneg hy hw
  rcases hy.eq_or_lt with he|hy
  · have hh := (mul_eq_zero.mp (hz he.symm)).resolve_left hx.ne'
    simp [hh]
  have ht := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at ht
  linarith only [mul_le_mul_of_nonneg_right ht hw]

def shannon {I : Type} [Fintype I] (s : I → ℝ) := -∑ i, s i * bits (s i)

theorem gibbs (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1)
    {m : Measurement A B} (h : allowed 2 (expect (spect U t)) m) :
    shannon t ≤ score (expect (spect U t)) m := by
  let w (i : A × B) (j : m.I) := expect (proj U i) (m.E j)
  have hw (i j) : 0 ≤ w i j := (proj_normal U i).pos _ (m.ps j)
  have hw1 (i) : ∑ j, w i j = 1 := prob_total (proj_normal U i) m
  have hw2 (j) : ∑ i, w i j = (m.E j).trace.re := sum_proj_expect U _
  have hx (j) : expect (spect U t) (m.E j) = ∑ i, t i * w i j := expect_spect U t _
  have hz (i j) (he : m.t j = 0) : t i * w i j = 0 := by
    apply le_antisymm _ (mul_nonneg (ht i) (hw i j))
    rw [← h.2 j he,hx]
    exact Finset.single_le_sum (f := fun k => t k * w k j)
      (fun k _ => mul_nonneg (ht k) (hw k j)) (Finset.mem_univ i)
  have ht' := h.1.2
  rw [cost_two h.1.1] at ht'
  simp only [candidate,trace_sum,trace_smul,Complex.re_sum,Complex.real_smul,
    Complex.re_ofReal_mul] at ht'
  have hnorm : ∑ j, expect (spect U t) (m.E j) = 1 := by
    simp only [hx]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hw1,mul_one,hs]
  have hh (j) : expect (spect U t) (m.E j) * log (m.t j) ≤
      (∑ i, t i * log (t i) * w i j) + m.t j * (m.E j).trace.re -
        expect (spect U t) (m.E j) := by
    rw [hx,Finset.sum_mul,← hw2,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => tangent_log (ht i) (m.nn j) (hw i j) (hz i j)
  have hv := Finset.sum_le_sum (s := Finset.univ) fun j _ => hh j
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hnorm,Finset.sum_comm (γ := m.I)] at hv
  simp only [← Finset.mul_sum,hw1,mul_one] at hv
  simp only [score,shannon,bits,← mul_div_assoc,← Finset.sum_div]
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  linarith only [ht',hv]

/-- The endpoint cross-entropy is von Neumann entropy, in bits, on every
unitary diagonalization of a density matrix. -/
theorem entropy_spectral (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) :
    spectralCross 2 (expect (spect U t)) = shannon t := by
  have hD : (spect U t).PosSemidef :=
    posSemidef_sum _ fun i _ => (proj_psd U i).smul (ht i)
  have hd := expect_normal hD ((spect_trace U t).trans hs)
  have hp : (2:ℝ) ∈ Ioc (1:ℝ) 2 := ⟨by norm_num,le_rfl⟩
  have h : allowed 2 (expect (spect U t)) (spectralTest U t ht) := by
    refine ⟨⟨hD,?_⟩,?_⟩
    · change cost 2 (spect U t) ≤ 1
      rw [cost_two hD,spect_trace,hs]
    · exact fun i hi => (spect_probs U t i).trans hi
  rw [spectral_reduction hd hp]
  apply le_antisymm _ (le_cross fun _ hm => gibbs U t ht hs hm)
  apply (cross_le hp hd h).trans_eq
  change -(∑ i, expect (spect U t) (proj U i) * bits (t i)) = _
  simp only [spect_probs,shannon]

theorem von_neumann (hD : D.PosSemidef) (ht : D.trace.re = 1) :
    spectralCross 2 (expect D) = shannon hD.isHermitian.eigenvalues := by
  have he : D = spect hD.isHermitian.eigenvectorUnitary hD.isHermitian.eigenvalues := by
    rw [spect_eq]; exact hD.isHermitian.spectral_theorem
  have hs := congrArg (fun T => T.trace.re) he
  simp only [ht,spect_trace] at hs
  exact (congrArg (fun T => spectralCross 2 (expect T)) he).trans
    (entropy_spectral _ _ hD.eigenvalues_nonneg hs.symm)


def entropy (ρ : Obs A B) := spectralCross (1+1) ρ
def divergence (p : ℝ) (ρ : Obs A B) := spectralCross p ρ - entropy ρ
def marginal (p : ℝ) (ρ : Obs A B) := entropy ρ + divergence p ρ

variable {σ : Obs A B}

theorem marginal_eq (p : ℝ) (σ : Obs A B) : marginal p σ = spectralCross p σ := by
  unfold marginal divergence
  ring

/-- Equation (5). The set contains exactly the finite values. Spectral
branches of zero comparison eigenvalue must have zero input probability. -/
theorem divergence_glb (hσ : Normal σ) (hp : p ∈ Ioc (1:ℝ) 2) :
    IsGLB {x : ℝ | ∃ m, Sharp m ∧ allowed p σ m ∧ score σ m - entropy σ = x}
      (divergence p σ) := by
  rw [divergence,spectral_reduction hσ hp]
  constructor
  · rintro _ ⟨m,_,hm,rfl⟩
    exact sub_le_sub (cross_le hp hσ hm) le_rfl
  · intro a ha
    apply le_sub_iff_add_le.mpr
    apply le_cross
    intro m hm
    obtain ⟨n,hn,he⟩ := sharp_exists hm.1.1
    have hb := sharp_covers hσ (m := m) (n := n) (by rw [he,sub_self]; exact .zero) hn hm.2
    have hh : a ≤ score σ n - entropy σ := ha ⟨n,hn,⟨he.symm ▸ hm.1,hb⟩,rfl⟩
    exact (le_sub_iff_add_le.mp hh).trans (sharp_score hσ (m := m) (n := n) (by rw [he,sub_self]; exact .zero) hn hm.2)

theorem entropy_record (hσ : Normal σ) (hd : d ∈ Ioo (0:ℝ) 1) :
    entropy (withRecord d σ) = entropy σ + bellEntropy d := by
  have hp : (2:ℝ) ∈ Ioc (1:ℝ) 2 := ⟨by norm_num,le_rfl⟩
  have hh := exact_increment hσ hd hp
  rw [← entropy_shift hd hp.1] at hh
  have hr := (radius_spec hd hp.1).1.1
  have hw (e : ℝ) (he : e = 1 ∨ e = -1) : witness 2 (radius d 2) e = 1 := by
    have hx := sign_pos (radius_spec hd hp.1).1 he
    norm_num [witness,coeff]
    exact hx.ne'
  simp only [shift,hw 1 (.inl rfl),hw (-1) (.inr rfl),bits,Real.log_one,zero_div,
    mul_zero,add_zero] at hh
  unfold entropy
  rw [one_add_one_eq_two]
  linarith

/-- Proposition 5.2, equation (16). -/
theorem exact_divergence (hσ : Normal σ) (hd : d ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (1:ℝ) 2) :
    divergence p (withRecord d σ) = divergence p σ + shift d p (radius d p) := by
  have h := exact_increment hσ hd (show p ∈ Ioc (1:ℝ) 2 from ⟨hp.1,hp.2.le⟩)
  unfold divergence
  rw [entropy_record hσ hd]
  linarith only [h,entropy_shift hd hp.1]

theorem spectator_value (hσ : Normal σ) (hd : d ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (1:ℝ) 2) :
    marginal p (withRecord d σ) - marginal p σ =
      -prob d 1 * bits (tau p (radius d p) 1) - prob d (-1) * bits (tau p (radius d p) (-1)) ∧
    marginal p (withRecord d σ) - marginal p σ = curve d p := by
  rw [marginal_eq,marginal_eq,tau_profile d p (radius_spec hd hp.1).1]
  have he := exact_increment hσ hd (show p ∈ Ioc (1:ℝ) 2 from ⟨hp.1,hp.2.le⟩)
  exact ⟨he,he⟩

end Mregs
