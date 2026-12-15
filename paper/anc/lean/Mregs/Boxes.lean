import Mregs.Accounting

/-! The finite-box argument and a simultaneous limit over finite sets of
directions. An ultrafilter replaces the diagonal subsequence in (21). -/
noncomputable section
open Filter Topology Set
namespace Mregs

variable {S : Type*} [AddCommMonoid S] {n : ℕ} {c : ℝ}

def translateBy (z : S) (f : S → ℝ) := fun y => f (z + y)

structure Average (S : Type*) where
  L : (S → ℝ) →ₗ[ℝ] ℝ
  constant : ∀ a, L (fun _ => a) = a
  mono : ∀ {f g}, (∀ y, f y ≤ g y) → L f ≤ L g

def startAvg (S : Type*) [AddCommMonoid S] : Average S where
  L := LinearMap.proj 0
  constant _ := rfl
  mono h := h 0

def sweep (n : ℕ) (z : S) (M : Average S) : Average S where
  L := {
    toFun f := (∑ i ∈ Finset.range (n+1), M.L (translateBy (i • z) f)) / (n+1 : ℝ)
    map_add' f g := by
      have h (a : S) : translateBy a (f+g) = translateBy a f + translateBy a g := rfl
      simp only [h,map_add,Finset.sum_add_distrib,add_div]
    map_smul' r f := by
      have h (a : S) : translateBy a (r • f) = r • translateBy a f := rfl
      simp only [h,map_smul,smul_eq_mul,← Finset.mul_sum,mul_div_assoc,RingHom.id_apply] }
  constant a := by
    change (∑ _i ∈ Finset.range (n+1), M.L (fun _ => a)) / (n+1 : ℝ) = a
    rw [M.constant,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  mono h := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => M.mono (fun y => h _))
    (by positivity)

omit [AddCommMonoid S] in
theorem avg_range (M : Average S) {f : S → ℝ} (hf : ∀ x, f x ∈ Icc 0 c) :
    M.L f ∈ Icc 0 c :=
  ⟨(M.constant 0).symm.le.trans (M.mono (fun x => (hf x).1)),
    (M.mono (g := fun _ => c) (fun x => (hf x).2)).trans (M.constant c).le⟩

def Controls (n : ℕ) (M : Average S) (x : S) :=
  ∀ (f : S → ℝ) (c : ℝ), (∀ y, f y ∈ Icc 0 c) →
    |M.L (translateBy x f) - M.L f| ≤ c / (n+1 : ℝ)

theorem sweep_controls (M : Average S) (n : ℕ) (z : S) : Controls n (sweep n z M) z := by
  intro f c hf
  let g (i : ℕ) := M.L (translateBy (i • z) f)
  have he (i : ℕ) : M.L (translateBy (i • z) (translateBy z f)) = g (i+1) := by
    unfold g
    congr 1
    funext y
    simp only [translateBy,add_smul,one_smul,add_left_comm,add_comm]
  have hg (i : ℕ) : g i ∈ Icc 0 c := avg_range M (fun y => hf _)
  change |(∑ i ∈ Finset.range (n+1), M.L (translateBy (i • z) (translateBy z f))) / (n+1 : ℝ) -
    (∑ i ∈ Finset.range (n+1), g i) / (n+1 : ℝ)| ≤ _
  simp only [he,← sub_div,← Finset.sum_sub_distrib,Finset.sum_range_sub,abs_div,
    abs_of_pos (show 0 < (n+1 : ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hg 0).1).trans (hg _).2,
    (sub_le_self _ (hg _).1).trans (hg 0).2⟩

theorem sweep_preserves {M : Average S} {x : S} (h : Controls n M x) (z : S) :
    Controls n (sweep n z M) x := by
  intro f c hf
  have he (i : ℕ) : translateBy (i • z) (translateBy x f) = translateBy x (translateBy (i • z) f) := by
    funext y; simp only [translateBy,add_left_comm]
  have hh (i : ℕ) : |M.L (translateBy (i • z) (translateBy x f)) - M.L (translateBy (i • z) f)| ≤
      c / (n+1 : ℝ) := by
    rw [he]
    exact h _ c (fun _ => hf _)
  change |(∑ i ∈ Finset.range (n+1), M.L (translateBy (i • z) (translateBy x f))) / (n+1 : ℝ) -
    (∑ i ∈ Finset.range (n+1), M.L (translateBy (i • z) f)) / (n+1 : ℝ)| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (show 0 < (n+1 : ℝ) by positivity),← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun i _ => hh i).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    mul_div_cancel₀ _ (by positivity : (n+1 : ℝ) ≠ 0)]

theorem finite_box (s : Finset S) (n : ℕ) : ∃ M : Average S, ∀ x ∈ s, Controls n M x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨startAvg S,by simp⟩
  | @insert z s _ ih =>
    obtain ⟨M,hM⟩ := ih
    refine ⟨sweep n z M,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact sweep_controls _ _ _
    · exact sweep_preserves (hM x h) _

open scoped Classical

def boxes (b : Finset S × ℕ) : Average S := (finite_box b.1 b.2).choose

def boxFilter (S : Type*) : Filter (Finset S × ℕ) := ↑(Ultrafilter.of (atTop : Filter (Finset S × ℕ)))

instance box_nonempty (S : Type*) : (boxFilter S).NeBot := by
  unfold boxFilter
  infer_instance

def sampled (f : S → ℝ) (b : Finset S × ℕ) : ℝ := (boxes b).L f
def mean (f : S → ℝ) := limUnder (boxFilter S) (sampled f)

theorem mean_limit {f : S → ℝ} (hf : ∀ y, f y ∈ Icc 0 c) :
    Tendsto (sampled f) (boxFilter S) (𝓝 (mean f)) := by
  let u : Ultrafilter (Finset S × ℕ) := Ultrafilter.of atTop
  have hu : Icc 0 c ∈ u.map (sampled f) :=
    Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall fun b => avg_range (boxes b) hf)
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hu
  apply tendsto_nhds_limUnder
  exact ⟨x,hx⟩

theorem mean_constant (S : Type*) [AddCommMonoid S] {f : S → ℝ} {a : ℝ} (h : ∀ y, f y = a) :
    mean f = a := by
  have he : sampled f = fun _ => a := by
    funext b
    rw [sampled,funext h,(boxes b).constant]
  rw [mean,he]
  exact tendsto_const_nhds.limUnder_eq

theorem mean_range {f : S → ℝ} (hf : ∀ y, f y ∈ Icc 0 c) : mean f ∈ Icc 0 c := by
  apply isClosed_Icc.mem_of_tendsto (mean_limit hf)
  exact Eventually.of_forall fun b => avg_range (boxes b) hf

theorem shift_limit (z : S) {f : S → ℝ} (hf : ∀ y, f y ∈ Icc 0 c) :
    mean (translateBy z f) = mean f := by
  have hu : boxFilter S ≤ atTop := Ultrafilter.of_le _
  have hz : Tendsto (fun b : Finset S × ℕ => b.2) (boxFilter S) atTop := by
    apply Tendsto.mono_left _ hu
    exact tendsto_atTop.mpr fun n => (eventually_ge_atTop (∅,n)).mono fun _ h => h.2
  have hc : Tendsto (fun b : Finset S × ℕ => c / (b.2 + 1 : ℝ)) (boxFilter S) (𝓝 0) := by
    simpa only [Function.comp_def,mul_one_div,mul_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hz).const_mul c
  have hl := ((mean_limit (f := translateBy z f) (c := c) (fun y => hf _)).sub (mean_limit hf)).abs
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto hl hc
  have hev := (eventually_ge_atTop (({z},0) : Finset S × ℕ)).filter_mono hu
  filter_upwards [hev] with b h
  have hz' : z ∈ b.1 := h.1 (Finset.mem_singleton_self z)
  exact (finite_box b.1 b.2).choose_spec z hz' f c hf

/-- The formula adds the first argument to a spectator. -/
def difference (F : S → ℝ) (x y : S) := F (x+y) - F y

structure BoundedGains (F k : S → ℝ) : Prop where
  bounded : ∀ x y, difference F x y ∈ Icc 0 (k x)

variable {F k : S → ℝ}

def additiveMean (h : BoundedGains F k) : S →+ ℝ where
  toFun x := mean (difference F x)
  map_zero' := mean_constant S (fun y => by simp [difference])
  map_add' x y := by
    have he : difference F (x+y) = translateBy y (difference F x) + difference F y := by
      funext u
      simp only [difference,translateBy,Pi.add_apply,add_assoc]; ring
    have hh := (mean_limit (f := translateBy y (difference F x)) (c := k x) (fun u => h.bounded x _)).add
      (mean_limit (h.bounded y))
    rw [shift_limit y (h.bounded x)] at hh
    apply tendsto_nhds_unique (mean_limit (h.bounded (x+y)))
    apply hh.congr
    intro b
    simp only [sampled,he,map_add]

theorem mean_average (h : BoundedGains F k) {I : Type} [Fintype I] (x : S) (w : I → ℝ) (u : I → S)
    (ha : ∀ y, ∑ i, w i * difference F (u i) y ≤ difference F x y) :
    ∑ i, w i * additiveMean h (u i) ≤ additiveMean h x := by
  have ht := tendsto_finsetSum Finset.univ
    (fun i _ => (mean_limit (h.bounded (u i))).const_mul (w i))
  apply le_of_tendsto_of_tendsto ht (mean_limit (h.bounded x))
  apply Eventually.of_forall
  intro b
  have hh := (boxes b).mono (f := ∑ i, w i • difference F (u i)) (g := difference F x)
    (fun y => by simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using ha y)
  simpa only [sampled,map_sum,map_smul,smul_eq_mul] using hh

theorem mean_close (h : BoundedGains F k) {x y : S} {r : ℝ}
    (hc : ∀ u, |difference F x u - difference F y u| ≤ r) :
    |additiveMean h x - additiveMean h y| ≤ r := by
  apply le_of_tendsto ((mean_limit (h.bounded x)).sub (mean_limit (h.bounded y))).abs
  apply Eventually.of_forall
  intro b
  have side (f g : S → ℝ) (hfg : ∀ u, f u - g u ≤ r) : sampled f b - sampled g b ≤ r := by
    rw [sampled,sampled,← map_sub]
    exact ((boxes b).mono (g := fun _ => r) hfg).trans ((boxes b).constant r).le
  exact abs_sub_le_iff.mpr ⟨side _ _ (fun u => (abs_sub_le_iff.mp (hc u)).1),
    side _ _ (fun u => (abs_sub_le_iff.mp (hc u)).2)⟩

end Mregs
