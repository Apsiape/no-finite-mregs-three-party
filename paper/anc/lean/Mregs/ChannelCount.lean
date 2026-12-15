import Mregs.Circuit

/-! The convergent gross-rate special case of (2). A finite-block
output is in the trace closure of circuits on the specified registers. -/
noncomputable section
open Matrix Real Set Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

theorem circuit_output {q : ℕ} {s t : Input} {N : Processor s.A s.B s.C Unit t.A t.B t.C}
    (h : Circuit q N) :
    ∃ o : Batch t.A t.B t.C, Network q (reg s) (outputList o) ∧
      N (ket s.ψ) () = forget o := by
  obtain ⟨o,lab,ho,he⟩ := refine_circuit h s.ψ s.unit
  refine ⟨o,ho,?_⟩
  rw [he]
  simp [labelled,mark,forget,Finset.sum_apply]

/-- No branch decomposition is imposed on the mixed output. -/
def ChannelLimit (q : ℕ) (x : Register) (t : Input) (Ω : Joint t.A t.B t.C) : Prop :=
  State Ω ∧ ∀ η : ℝ, 0 < η →
    ∃ (s : Input) (_ : reg s = x) (N : Processor s.A s.B s.C Unit t.A t.B t.C),
      Circuit q N ∧ halfTrace (Ω - N (ket s.ψ) ()) ≤ η

theorem limit_refinement {q : ℕ} {x : Register} {t : Input} {Ω : Joint t.A t.B t.C}
    (h : ChannelLimit q x t Ω) : Reachable q x t Ω := by
  refine ⟨h.1,fun η hη => ?_⟩
  obtain ⟨s,rfl,N,hn,he⟩ := h.2 η hη
  obtain ⟨o,ho,hh⟩ := circuit_output (s := s) (t := t) hn
  exact ⟨o,ho,hh ▸ he⟩

def ChannelArrow (n : ℕ → ℕ) (src dst : ℕ → Register) : Prop :=
  ∃ (q : ℕ → ℕ) (t : ℕ → Input) (Ω : ∀ j, Joint (t j).A (t j).B (t j).C),
    Tendsto (fun j => (q j : ℝ) / n j) atTop (𝓝 0) ∧
    (∀ j, reg (t j) = dst j ∧ ChannelLimit (q j) (src j) (t j) (Ω j)) ∧
    Tendsto (fun j => halfTrace (ket (t j).ψ - Ω j)) atTop (𝓝 0)

theorem channel_arrow {n : ℕ → ℕ} {src dst : ℕ → Register} (h : ChannelArrow n src dst) :
    PhysicalArrow n src dst := by
  obtain ⟨q,t,Ω,hq,ht,he⟩ := h
  exact ⟨q,_,hq,he,fun j => ⟨t j,(ht j).1,Ω j,limit_refinement (ht j).2,le_rfl⟩⟩

variable {k : ℕ}

/-- Independent block sizes and separate integer counts with common
nonnegative two-sided finite rates. -/
def TwoSided (g : Fin k → Register) (ψ : Register) (x y : Fin k → ℝ) : Prop :=
  (0 ≤ x ∧ 0 ≤ y) ∧
  (∃ (n : ℕ → ℕ) (a b : ℕ → Fin k → ℕ),
    Tendsto n atTop atTop ∧ Rates n a x ∧ Rates n b y ∧
    ChannelArrow n (fun j => n j • ψ + bundle g (b j)) (fun j => bundle g (a j))) ∧
  (∃ (m : ℕ → ℕ) (a b : ℕ → Fin k → ℕ),
    Tendsto m atTop atTop ∧ Rates m a x ∧ Rates m b y ∧
    ChannelArrow m (fun j => bundle g (a j)) (fun j => m j • ψ + bundle g (b j)))

def Admits (g : Fin k → Register) (d : Overlap) := ∃ x y, TwoSided g (family d) x y

theorem two_sided_refinement {g : Fin k → Register} {ψ : Register} {x y : Fin k → ℝ}
    (h : TwoSided g ψ x y) : Reversible g ψ x y := by
  obtain ⟨hn,⟨n,a,b,hl,ha,hb,hf⟩,⟨m,c,d,hm,hc,hd,hr⟩⟩ := h
  exact ⟨hn,⟨n,a,b,hl,ha,hb,channel_arrow hf⟩,⟨m,c,d,hm,hc,hd,channel_arrow hr⟩⟩

/-- Analogue of (20) in the gross-rate special case. -/
theorem equation20 {g : Fin k → Register} {ψ : Register} {x y : Fin k → ℝ}
    (h : TwoSided g ψ x y) (p : Parameter) :
    measureE p ψ = ∑ i, (x i - y i) * measureE p (g i) :=
  physical_balance (two_sided_refinement h) p

/-- Gross-rate case of Theorem A, including the k+1 explicit test states. -/
theorem theoremA_channels (g : Fin k → Register) :
    Finite {d // Admits g d} ∧ Nat.card {d // Admits g d} ≤ k ∧
      ∃ i : Fin (k+1), ¬ Admits g (testPoint i) := by
  have hr (d) : Admits g d → GeneratesFamily g d := by
    rintro ⟨x,y,h⟩
    exact ⟨x,y,two_sided_refinement h⟩
  obtain ⟨hf,hc⟩ := theoremA g
  let ι : {d // Admits g d} → {d // GeneratesFamily g d} := fun d => ⟨d.val,hr d.val d.property⟩
  have hi : Function.Injective ι := fun _ _ he =>
    Subtype.ext (congrArg (fun z : {d // GeneratesFamily g d} => z.val) he)
  obtain ⟨i,hh⟩ := theoremA_test g
  exact ⟨Finite.of_injective ι hi,(Nat.card_le_card_of_injective ι hi).trans hc,
    i,fun h => hh (hr _ h)⟩

theorem no_finite_list (g : Fin k → Register) :
    ¬ ∀ ψ : Vectors Bool Bool Bool, ∃ x y, TwoSided g (wire ψ.val ψ.property) x y := by
  intro h
  obtain ⟨i,hi⟩ := (theoremA_channels g).2.2
  exact hi (h ⟨records (testPoint i),records_unit (testPoint i).property⟩)

end Mregs
