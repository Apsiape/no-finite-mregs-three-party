import Mregs.Schmidt

/-! Tensor products and pinching of rectangular coefficient matrices. -/
noncomputable section
open Matrix Real
open scoped Matrix ComplexOrder
namespace Mregs

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] {p : ℝ}

def pairVec (x : A → ℂ) (y : B → ℂ) (i : A × B) := x i.1 * y i.2
def tens (M : Matrix A B ℂ) (N : Matrix C D ℂ) : Matrix (A × C) (B × D) ℂ :=
  .of fun i j => M i.1 j.1 * N i.2 j.2

theorem corr_pair (x u : A → ℂ) (y v : B → ℂ) :
    corr (pairVec x y) (pairVec u v) = corr x u * corr y v := by
  simp only [corr,dotProduct,pairVec,Pi.star_apply,star_mul,Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype I] [Fintype J] in
theorem frame_pair {u : I → A → ℂ} {v : J → B → ℂ} (hu : Frame u) (hv : Frame v) :
    Frame (fun i : I × J => pairVec (u i.1) (v i.2)) := by
  constructor
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    rw [corr_pair]
    by_cases hi : i = k
    · have hj : j ≠ l := fun he => h (Prod.ext hi he)
      rw [hv.orth _ _ hj,mul_zero]
    · rw [hu.orth _ _ hi,zero_mul]
  · rintro ⟨i,j⟩
    rw [corr_pair]
    rcases hu.norm i with h|h <;> rcases hv.norm j with g|g <;> simp [h,g]

omit [Fintype A] [Fintype C] in
theorem tens_action (M : Matrix A B ℂ) (N : Matrix C D ℂ) (x : B → ℂ) (y : D → ℂ) :
    tens M N *ᵥ pairVec x y = pairVec (M *ᵥ x) (N *ᵥ y) := by
  funext i
  simp only [tens,of_apply,pairVec,mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem expansion_entry {M : Matrix A B ℂ} {s : I → ℝ} {u : I → A → ℂ} {v : I → B → ℂ}
    (h : Expansion M s u v) (a : A) (b : B) :
    M a b = ∑ i, (s i : ℂ) * star (v i b) * u i a := by
  classical
  simpa only [mulVec_single_one,col_apply,Finset.sum_apply,corr,dotProduct_single_one,
    Pi.star_apply,Pi.smul_apply,smul_eq_mul] using congrFun (h.reconstruct (Pi.single b 1)) a

omit [Fintype A] in
theorem reconstruct_of_entries {M : Matrix A B ℂ} {s : I → ℝ} {u : I → A → ℂ} {v : I → B → ℂ}
    (h : ∀ a b, M a b = ∑ i, (s i : ℂ) * star (v i b) * u i a) (x : B → ℂ) :
    M *ᵥ x = ∑ i, ((s i : ℂ) * corr (v i) x) • u i := by
  funext a
  simp only [mulVec,dotProduct,h,Finset.sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    corr,Pi.star_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

theorem tens_expansion {M : Matrix A B ℂ} {s : I → ℝ} {u : I → A → ℂ} {v : I → B → ℂ}
    {N : Matrix C D ℂ} {t : J → ℝ} {w : J → C → ℂ} {z : J → D → ℂ}
    (h : Expansion M s u v) (g : Expansion N t w z) :
    Expansion (tens M N) (fun i : I × J => s i.1 * t i.2)
      (fun i => pairVec (u i.1) (w i.2)) (fun i => pairVec (v i.1) (z i.2)) := by
  refine ⟨fun _ => mul_nonneg (h.pos _) (g.pos _),frame_pair h.left g.left,
    frame_pair h.right g.right,?_,?_⟩
  · intro i
    rw [amplitude,tens_action,corr_pair,← amplitude,← amplitude,h.matchAmp,g.matchAmp,Complex.ofReal_mul]
  · apply reconstruct_of_entries
    intro a b
    rw [tens,of_apply,expansion_entry h,expansion_entry g,Finset.sum_mul_sum,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [pairVec,star_mul,Complex.ofReal_mul]
    ring

theorem sch_tensor (hp : 1 ≤ p) (M : Matrix A B ℂ) (N : Matrix C D ℂ) :
    sch p (tens M N) = sch p M * sch p N := by
  obtain ⟨_,_,h⟩ := exists_expansion M
  obtain ⟨_,_,g⟩ := exists_expansion N
  have hm : mass p (tens M N) = mass p M * mass p N := by
    rw [mass_expansion hp (tens_expansion h g),mass,mass,Fintype.sum_prod_type,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Real.mul_rpow (h.pos i) (g.pos j)
  rw [sch,hm,Real.mul_rpow (mass_nn p M) (mass_nn p N)]
  rfl

def key [DecidableEq A] (i : A) := (Pi.single i (1:ℂ) : A → ℂ)

theorem frame_key [DecidableEq A] : Frame (@key A _) := by
  have h (i j : A) : corr (key i) (key j) = if i = j then 1 else 0 := by
    rw [corr,key,key,dotProduct_single_one,Pi.star_apply,Pi.single_apply]
    split <;> rename_i he <;> simp_all [eq_comm]
  exact ⟨fun i j hij => by rw [h,ite_eq_right hij],fun i => .inr (by rw [h,ite_eq_left rfl])⟩

theorem diagonal_expansion [DecidableEq A] {s : A → ℝ} (hs : ∀ i, 0 ≤ s i) :
    Expansion (diagonal (fun i => (s i : ℂ))) s key key := by
  refine ⟨hs,frame_key,frame_key,?_,?_⟩
  · intro i
    simp [amplitude,key,corr,dotProduct_single]
  · apply reconstruct_of_entries
    intro a b
    rw [Finset.sum_eq_single a]
    · by_cases h : a = b
      · simp [key,h]
      · simp [key,h,Ne.symm h]
    · intro i _ hi
      simp [key,Pi.single_apply,Ne.symm hi]
    · simp

theorem sch_diagonal (hp : 1 ≤ p) [DecidableEq A] {s : A → ℝ} (hs : ∀ i, 0 ≤ s i) :
    sch p (diagonal (fun i => (s i : ℂ))) = (∑ i, s i ^ p) ^ (1/p) := by
  rw [sch,mass_expansion hp (diagonal_expansion hs)]

def block (M : Matrix (Bool × A) (Bool × B) ℂ) (b : Bool) : Matrix A B ℂ :=
  .of fun i j => M (b,i) (b,j)

def splitFrame (u v : I → A → ℂ) (j : Bool × I) :=
  pairVec (key j.1) (if j.1 then v j.2 else u j.2)

omit [Fintype I] in
theorem split_frame {u v : I → A → ℂ} (h : Frame u) (g : Frame v) : Frame (splitFrame u v) := by
  have he (b : Bool) : corr (key b) (key b) = 1 := by simp [key,corr,dotProduct_single]
  constructor
  · rintro ⟨b,i⟩ ⟨c,j⟩ hne
    simp only [splitFrame,corr_pair]
    by_cases hb : b = c
    · subst c
      have hij : i ≠ j := fun hh => hne (Prod.ext rfl hh)
      cases b <;> simp [h.orth _ _ hij,g.orth _ _ hij]
    · rw [frame_key.orth _ _ hb,zero_mul]
  · rintro ⟨b,i⟩
    simp only [splitFrame,corr_pair,he,one_mul]
    cases b
    · exact h.norm i
    · exact g.norm i

theorem block_amp (M : Matrix (Bool × A) (Bool × B) ℂ) (x : A → ℂ) (y : B → ℂ) (b : Bool) :
    amplitude M (pairVec (key b) x) (pairVec (key b) y) = amplitude (block M b) x y := by
  cases b <;> simp [amplitude,corr,pairVec,key,block,dotProduct,mulVec,Fintype.sum_prod_type,
    Pi.single_apply]

theorem pinch (hp : 1 ≤ p) (M : Matrix (Bool × A) (Bool × B) ℂ) :
    (sch p (block M false)^p + sch p (block M true)^p) ^ (2/p) ≤ sch p M ^ 2 := by
  obtain ⟨u,v,h⟩ := exists_expansion (block M false)
  obtain ⟨w,z,g⟩ := exists_expansion (block M true)
  have hh := test_mass hp M (split_frame h.left g.left) (split_frame h.right g.right)
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm] at hh
  simp only [splitFrame,Bool.false_eq_true,ite_false,ite_true,block_amp,h.matchAmp,g.matchAmp,
    Complex.norm_real,Real.norm_of_nonneg (singular_nonneg _ _)] at hh
  have hp0 : 0 < p := by linarith
  rw [sch_pow hp0,sch_pow hp0]
  apply (Real.rpow_le_rpow (add_nonneg (mass_nn _ _) (mass_nn _ _)) hh
    (show 0 ≤ 2 / p by positivity)).trans_eq
  rw [sch,← Real.rpow_mul_natCast (mass_nn p M)]
  congr 1
  push_cast
  ring

end Mregs
