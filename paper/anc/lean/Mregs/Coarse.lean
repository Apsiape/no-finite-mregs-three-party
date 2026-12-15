import Mregs.Identity

/-! Coarse-grained pure outcomes of limiting instruments. Compare their
expectations with those of a refinement, allowing the terminal probabilities
and conditional states both to vary. -/
noncomputable section
open Matrix Real Set Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C G : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype G] [DecidableEq G]

theorem small_effect {T : Op A B} (hd : T.IsHermitian) {ρ : Obs A B} (hn : Normal ρ) :
    |ρ T| ≤ (1+1) * halfTrace T := by
  let U := hd.eigenvectorUnitary
  let r := hd.eigenvalues
  have he : T = spect U r := by rw [spect_eq]; exact hd.spectral_theorem
  have hi (i) : |r i * ρ (proj U i)| ≤ |r i| := by
    rw [abs_mul,abs_of_nonneg (hn.pos _ (proj_psd _ _))]
    exact mul_le_of_le_one_right (abs_nonneg _) ((expect_bound hn (proj_psd U i)).trans
      (proj_trace U i).le)
  rw [halfTrace,dite_eq_left hd,mul_div_cancel₀ _ (by norm_num : (1:ℝ)+1 ≠ 0),
    show ρ T = ρ (spect U r) from congrArg ρ he,spect,map_sum]
  simp only [map_smul,smul_eq_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hi i)

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype G] in
theorem labelled_ps (o : Batch A B C) (lab : Fin o.n → G) (j : G) :
    (labelled o lab j).PosSemidef := by
  rw [labelled,Finset.sum_apply]
  apply posSemidef_sum
  intro i _
  rw [Pi.smul_apply]
  apply PosSemidef.smul _ (o.nn i)
  unfold mark
  split
  · exact ket_ps _
  exact .zero

def hit (u : G → Vectors A B C) (o : Batch A B C) (lab : Fin o.n → G) (j : G) :=
  expect (ket (u j).val) (labelled o lab j)

theorem hit_sum (u : G → Vectors A B C) (o : Batch A B C) (lab : Fin o.n → G) (f : G → ℝ) :
    ∑ j, hit u o lab j * f j =
      ∑ i, o.w i * ((1 - pureDist (o.φ i) (u (lab i)).val ^ 2) * f (lab i)) := by
  have hh (i j) : expect (ket (u j).val) (mark (lab i) (ket (o.φ i)) j) =
      if lab i = j then 1 - pureDist (o.φ i) (u j).val ^ 2 else 0 := by
    unfold mark
    split
    · rw [(pure_distance_split (whole_state (o.unit i)) (whole_state (u j).property)).1,
        sub_sub_cancel,← (ket_overlap _ _).1,trace_mul_comm]
      rfl
    · exact map_zero _
  simp only [hit,labelled,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,smul_eq_mul,hh,
    Finset.sum_mul,mul_ite,mul_zero,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_assoc]

theorem loss_sum (u : G → Vectors A B C) (o : Batch A B C) (lab : Fin o.n → G) :
    ∑ i, o.w i * pureDist (o.φ i) (u (lab i)).val ^ 2 = 1 - ∑ j, hit u o lab j := by
  have hh := hit_sum u o lab (fun _ => 1)
  simp only [mul_one,mul_sub,Finset.sum_sub_distrib,o.total] at hh
  rw [hh,sub_sub_cancel]

omit [Fintype G] in
theorem hit_error (u : G → Vectors A B C) (o : Batch A B C) (lab : Fin o.n → G)
    (j : G) {w : ℝ} (hw : 0 ≤ w) :
    |w - hit u o lab j| ≤ (1+1) * halfTrace (w • ket (u j).val - labelled o lab j) := by
  have hh := small_effect (((ket_ps (u j).val).smul hw).isHermitian.sub
    (labelled_ps o lab j).isHermitian) (state_normal (whole_state (u j).property))
  rw [map_sub,map_smul,smul_eq_mul,pure_survival (u j).property,mul_one] at hh
  exact hh


omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem test_cost {f : Vectors A B C → ℝ} (hf : testable f) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, ∀ ψ φ : Vectors A B C,
      |f ψ - (1 - pureDist ψ.val φ.val ^ 2) * f φ| ≤ ε + K * pureDist ψ.val φ.val ^ 2 := by
  obtain ⟨⟨M,hM⟩,hc⟩ := hf
  obtain ⟨d,hd,hc⟩ := hc ε he
  refine ⟨M + (M+M) / d^2,fun ψ φ => ?_⟩
  let t := pureDist ψ.val φ.val
  have h0 := (abs_nonneg _).trans (hM ψ)
  have hh : |f ψ - f φ| ≤ ε + (M+M) / d^2 * t^2 := by
    rcases lt_or_ge t d with h|h
    · exact (hc ψ φ h).trans (le_add_of_nonneg_right (by positivity))
    · apply (abs_sub _ _).trans
      apply (add_le_add (hM _) (hM _)).trans
      apply le_add_of_nonneg_of_le he.le
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  change |f ψ - (1 - t^2)*f φ| ≤ ε + _ * t^2
  rw [sub_mul,one_mul,← sub_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
  linarith only [hh,mul_le_mul_of_nonneg_left (hM φ) (sq_nonneg t)]

theorem test_bound {f : Vectors A B C → ℝ} {ε K : ℝ}
    (h : ∀ ψ φ : Vectors A B C,
      |f ψ - (1 - pureDist ψ.val φ.val ^ 2) * f φ| ≤ ε + K * pureDist ψ.val φ.val ^ 2)
    (u : G → Vectors A B C) (o : Batch A B C) (lab : Fin o.n → G) :
    |batchEval o f - ∑ j, hit u o lab j * f (u j)| ≤ ε + K * (1 - ∑ j, hit u o lab j) := by
  rw [hit_sum u o lab (fun j => f (u j)),batchEval,← Finset.sum_sub_distrib,← loss_sum u o lab]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h ⟨o.φ i,o.unit i⟩ (u (lab i))) (o.nn i)
  simp only [← mul_sub,abs_mul,abs_of_nonneg (o.nn _)]
  apply hh.trans
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,o.total,one_mul,Finset.mul_sum]
  apply le_of_eq
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tests_converge {f : Vectors A B C → ℝ} (hf : testable f) {u : G → Vectors A B C}
    {o : ℕ → Batch A B C} {lab : ∀ n, Fin (o n).n → G} {w : G → ℝ} (h1 : ∑ j, w j = 1)
    (hh : ∀ j, Tendsto (fun n => hit u (o n) (lab n) j) atTop (𝓝 (w j))) :
    Tendsto (fun n => batchEval (o n) f) atTop (𝓝 (∑ j, w j * f (u j))) := by
  have hv := tendsto_finsetSum Finset.univ fun j _ => (hh j).mul_const (f (u j))
  have hz := tendsto_finsetSum Finset.univ fun j _ => hh j
  rw [h1] at hz
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨K,hK⟩ := test_cost hf (show 0 < ε/3 by positivity)
  have hb := ((((tendsto_const_nhds (x := (1:ℝ))).sub hz).const_mul K).const_add (ε/3))
  rw [sub_self,mul_zero,add_zero] at hb
  have hsmall := hb.eventually (gt_mem_nhds (show ε/3 < ε/2 by linarith))
  have hnear := (Metric.tendsto_nhds.mp hv) (ε/2) (by positivity)
  filter_upwards [hsmall,hnear] with n hn hr
  have ha := (test_bound hK u (o n) (lab n)).trans_lt hn
  rw [Real.dist_eq] at hr ⊢
  apply lt_of_le_of_lt (abs_sub_le _ _ _)
  exact (add_lt_add ha hr).trans_eq (add_halves _)


theorem zero_network {x : Register} {o : Ensemble Register} (h : Network 0 x o) : FiniteLOCC x o := by
  generalize he : 0 = q at h
  induction h with
  | classicalPart _ h => exact h
  | send => simp at he
  | step hw ht hm l _ o hh ih => exact .step hw ht hm l (fun j => ih j he) o hh

/-- Trace closure of finite CP instrument trees with a fixed list of
classical output labels. The ideal block at j has trace t.w j. -/
def InstrumentLimit (x : Register) (t : Batch A B C) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (s : Input) (_ : reg s = x) (N : Processor s.A s.B s.C (Fin t.n) A B C),
    Circuit 0 N ∧ ∀ j, halfTrace (t.w j • ket (t.φ j) - N (ket s.ψ) j) ≤ η

theorem instrument_law {x : Register} {t : Batch A B C} (h : InstrumentLimit x t) :
    PureLOCC x (batchEval t) := by
  let u (j : Fin t.n) : Vectors A B C := ⟨t.φ j,t.unit j⟩
  have hb (n : ℕ) : ∃ (o : Batch A B C) (lab : Fin o.n → Fin t.n),
      FiniteLOCC x (outputList o) ∧
      ∀ j, |t.w j - hit u o lab j| ≤ (1+1) * (1 / (n+1 : ℝ)) := by
    obtain ⟨s,rfl,N,hn,he⟩ := h _ (by positivity : (0:ℝ) < 1 / (n+1 : ℝ))
    obtain ⟨o,l,ho,hm⟩ := refine_circuit hn s.ψ s.unit
    refine ⟨o,l,zero_network ho,fun j => ?_⟩
    rw [hm] at he
    exact (hit_error u o l j (t.nn j)).trans (mul_le_mul_of_nonneg_left (he j) (by norm_num))
  choose o lab hg he using hb
  have hh (j) : Tendsto (fun n => hit u (o n) (lab n) j) atTop (𝓝 (t.w j)) := by
    have hz := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1+1)
    rw [mul_zero] at hz
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq,abs_sub_comm]
    exact (he n j).trans_lt hn
  intro s hs ε hε
  have hev : ∀ᶠ n in atTop, ∀ f ∈ s, |batchEval t f - batchEval (o n) f| < ε := by
    apply (eventually_all_finset s).mpr
    intro f hf
    have hl : Tendsto (fun n => batchEval (o n) f) atTop (𝓝 (batchEval t f)) :=
      tests_converge (hs f hf) t.total hh
    filter_upwards [Metric.tendsto_nhds.mp hl ε hε] with n hn
    rw [abs_sub_comm,← Real.dist_eq]; exact hn
  obtain ⟨n,hn⟩ := hev.exists
  exact ⟨o n,hg n,hn⟩

theorem labelled_average (p : Parameter) {x : Register} {t : Batch A B C} (h : InstrumentLimit x t) :
    ∑ j, t.w j * measureE p (wire (t.φ j) (t.unit j)) ≤ measureE p x :=
  average_limit p (instrument_law h)

end Mregs
