import Mregs.Transfer

/-! Finite adaptive protocols, with a worst-case qubit allowance.
The classical transcript can control each later operation and each route. -/
noncomputable section
open Matrix Real Set Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

inductive Network : ℕ → Register → Ensemble Register → Prop where
  | classicalPart {x : Register} {o : Ensemble Register} (q : ℕ) (h : FiniteLOCC x o) :
      Network q x o
  | send {q : ℕ} {x y : Register} {o : Ensemble Register} (h : Send x y) (tail : Network q y o) :
      Network (q+1) x o
  | step {J : Type} [Fintype J] {q : ℕ} {w : J → ℝ} {x : Register} {u : J → Register}
      (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) (hm : LocalMove w x u)
      (l : J → Ensemble Register) (sub : ∀ j, Network q (u j) (l j))
      (o : Ensemble Register) (h : ∀ v, average o v = ∑ j, w j * average (l j) v) :
      Network q x o

theorem network_bound (p : Parameter) {q : ℕ} {x : Register} {o : Ensemble Register}
    (h : Network q x o) : average o (measureE p) ≤ measureE p x + q * measureE p threeLinks := by
  induction h with
  | classicalPart q h =>
    exact (locc_measure p h).trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (measure_bounds p threeLinks).1))
  | send h _ ih =>
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [send_bound p h,ih]
  | step hw ht hm l _ o he ih =>
    rw [he]
    apply (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i) (hw i)).trans
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ht,one_mul]
    exact add_le_add (move_measure p hw ht hm) le_rfl

def links : Fin 3 → Register := ![pairAB,pairAC,pairBC]

theorem equal_allowance (q : ℕ) : bundle links (fun _ => q) = q • threeLinks := by
  simp [bundle,Fin.sum_univ_succ,links,threeLinks,add_assoc]

/-- The allowance overestimates a q-qubit protocol by keeping q Bell pairs
on each link. This permits every adaptive choice of route. -/
def assisted : Scenario Register where
  size := width
  positive := width_nonneg
  dist := gap
  pair := links
  permits z o := ∃ (x : Register) (q : ℕ), z = x + q • threeLinks ∧ Network q x o

theorem good_E (p : Parameter) : Good assisted (measureE p) := by
  refine ⟨measure_bounds p,?_,fun _ => uniform_measure p⟩
  rintro _ o ⟨x,q,rfl,h⟩
  rw [map_add,map_nsmul,nsmul_eq_mul]
  exact network_bound p h

/-- Closure in trace distance on exactly the designated registers. -/
def Reachable (q : ℕ) (x : Register) (u : Input) (Ω : Op (u.A × u.B) u.C) : Prop :=
  State Ω ∧ ∀ η : ℝ, 0 < η → ∃ o : Batch u.A u.B u.C,
    Network q x (outputList o) ∧ halfTrace (Ω - forget o) ≤ η

def physicalError (q : ℕ) (x y : Register) (ε : ℝ) : Prop :=
  ∃ (u : Input) (_ : reg u = y) (Ω : Op (u.A × u.B) u.C),
    Reachable q x u Ω ∧ halfTrace (ket u.ψ - Ω) ≤ ε

theorem finite_target (q : ℕ) (x : Register) (u : Input) (o : Batch u.A u.B u.C)
    (h : Network q x (outputList o)) (ε : ℝ) (he : halfTrace (ket u.ψ - forget o) ≤ ε) :
    physicalError q x (reg u) ε := by
  refine ⟨u,rfl,forget o,⟨forget_state _,fun η hη => ⟨o,h,?_⟩⟩,he⟩
  rw [sub_self]
  have hz := (isHermitian_zero (n := (u.A × u.B) × u.C) (α := ℂ))
  rw [halfTrace,dite_eq_left hz]
  have hs : spect hz.eigenvectorUnitary hz.eigenvalues = 0 := by
    rw [spect_eq]; exact hz.spectral_theorem.symm
  have hv (i) : hz.eigenvalues i = 0 := by
    rw [← spect_probs hz.eigenvectorUnitary hz.eigenvalues i,hs]
    simp [expect]
  simpa only [hv,abs_zero,Finset.sum_const_zero,zero_div] using hη.le

theorem approximate_output {q : ℕ} {x y : Register} {ε : ℝ}
    (h : physicalError q x y ε) (η : ℝ) (hη : 0 < η) :
    ∃ o : Ensemble Register, Network q x o ∧ (∀ i, width (o.state i) = width y) ∧
      ∑ i, o.w i * gap (o.state i) y ^ 2 ≤ ε + η := by
  obtain ⟨u,rfl,Ω,⟨hs,hf⟩,he⟩ := h
  obtain ⟨o,ho,hg⟩ := hf η hη
  refine ⟨outputList o,ho,fun i => rfl,?_⟩
  let ρ := expect (ket u.ψ)
  have hn := state_normal (whole_state u.unit)
  have h1 := (halfTrace_effect (whole_state u.unit) hs hn).trans he
  have h2 := (halfTrace_effect hs (forget_state o) hn).trans hg
  rw [pure_survival u.unit] at h1
  have hx : 1 - ρ (forget o) ≤ ε + η := by
    unfold ρ; linarith only [h1,h2]
  unfold ρ at hx
  rw [← batch_overlap o u.unit] at hx
  apply le_trans _ hx
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (gap_nonneg _ _) (gap_le (o.unit i) u.unit) 2) (o.nn i)

/-- On each leg the half trace norm of the whole output error tends to zero.
The number of qubits, including all possible routes, is sublinear. -/
def PhysicalArrow (n : ℕ → ℕ) (src dst : ℕ → Register) : Prop :=
  ∃ (q : ℕ → ℕ) (ε : ℕ → ℝ),
    Tendsto (fun j => (q j : ℝ) / n j) atTop (𝓝 0) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ j, physicalError (q j) (src j) (dst j) (ε j)

theorem arrow_bridge {n : ℕ → ℕ} {src dst : ℕ → Register} (h : PhysicalArrow n src dst) :
    Arrow assisted n src dst := by
  obtain ⟨q,ε,hq,he,hf⟩ := h
  apply closure_arrow (q := fun j _ => q j) (fun _ => hq) he
  intro j η hη
  obtain ⟨o,ho,hs,ht⟩ := approximate_output (hf j) η hη
  exact ⟨o,⟨src j,q j,congrArg (src j + ·) (equal_allowance _),ho⟩,hs,ht⟩


variable {k : ℕ}

def Reversible (g : Fin k → Register) (ψ : Register) (x y : Fin k → ℝ) : Prop :=
  (0 ≤ x ∧ 0 ≤ y) ∧
  (∃ (n : ℕ → ℕ) (a b : ℕ → Fin k → ℕ),
    Tendsto n atTop atTop ∧ Rates n a x ∧ Rates n b y ∧
    PhysicalArrow n (fun j => n j • ψ + bundle g (b j)) (fun j => bundle g (a j))) ∧
  (∃ (m : ℕ → ℕ) (a b : ℕ → Fin k → ℕ),
    Tendsto m atTop atTop ∧ Rates m a x ∧ Rates m b y ∧
    PhysicalArrow m (fun j => bundle g (a j)) (fun j => m j • ψ + bundle g (b j)))

def GeneratesFamily (g : Fin k → Register) (d : Overlap) := ∃ x y, Reversible g (family d) x y

theorem exchange_bridge {g : Fin k → Register} {ψ : Register} {x y : Fin k → ℝ}
    (h : Reversible g ψ x y) : Exchange assisted g ψ x y := by
  obtain ⟨hn,⟨n,a,b,hl,ha,hb,hf⟩,⟨m,c,d,hm,hc,hd,hr⟩⟩ := h
  exact ⟨hn,⟨n,a,b,hl,ha,hb,arrow_bridge hf⟩,⟨m,c,d,hm,hc,hd,arrow_bridge hr⟩⟩

theorem physical_balance {g : Fin k → Register} {ψ : Register} {x y : Fin k → ℝ}
    (h : Reversible g ψ x y) (p : Parameter) :
    measureE p ψ = ∑ i, (x i - y i) * measureE p (g i) :=
  balance (good_E p) (exchange_bridge h)

theorem generation_bridge {g : Fin k → Register} {d : Overlap} (h : GeneratesFamily g d) :
    Generates assisted g (family d) := by
  obtain ⟨x,y,h⟩ := h
  exact ⟨x,y,exchange_bridge h⟩

/-- Gross-rate case of Theorem A with separate block sequences and arbitrary registers on the list. -/
theorem theoremA (g : Fin k → Register) :
    Finite {d // GeneratesFamily g d} ∧ Nat.card {d // GeneratesFamily g d} ≤ k := by
  obtain ⟨hf,hc⟩ := profile_count g family measureE good_E measure_family
  let ι : {d // GeneratesFamily g d} → {d // Generates assisted g (family d)} :=
    fun d => ⟨d.val,generation_bridge d.property⟩
  have hi : Function.Injective ι := fun _ _ he => Subtype.ext (congrArg (fun z : {d // Generates assisted g (family d)} => z.val) he)
  exact ⟨Finite.of_injective ι hi,(Nat.card_le_card_of_injective ι hi).trans hc⟩

theorem theoremA_test (g : Fin k → Register) :
    ∃ i : Fin (k+1), ¬ GeneratesFamily g (testPoint i) := by
  obtain ⟨i,hi⟩ := missed_testPoint g family measureE good_E measure_family
  exact ⟨i,fun hg => hi (generation_bridge hg)⟩

end Mregs
