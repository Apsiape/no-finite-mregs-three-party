import Mregs.Net

/-! Finite lists and arbitrary repertoires. A target may choose its own
list but every count on both legs must refer to that one list. -/
noncomputable section
open Filter Topology Set
namespace Mregs

variable {k : ℕ}

/-- Ordinary generation in Section 1.2 has identically zero borrowing. -/
def Ordinary (g : Fin k → Register) (ψ : Register) : Prop :=
  ∃ z : Fin k → ℝ,
    (∃ n a, NetLeg n a 0 z ∧
      ChannelArrow n (fun j => n j • ψ) (fun j => bundle g (a j))) ∧
    (∃ m a, NetLeg m a 0 z ∧
      ChannelArrow m (fun j => bundle g (a j)) (fun j => m j • ψ))

theorem ordinary_net {g : Fin k → Register} {ψ : Register}
    (h : Ordinary g ψ) : ∃ z, NetTwoSided g ψ z := by
  obtain ⟨z,⟨n,a,hn,hf⟩,⟨m,c,hm,hr⟩⟩ := h
  refine ⟨z,⟨n,a,0,hn,?_⟩,⟨m,c,0,hm,?_⟩⟩
  · simpa [bundle] using hf
  · simpa [bundle] using hr

def FromSet (S : Set Register) (ψ : Register) : Prop :=
  ∃ (l : ℕ) (g : Fin l → Register), (∀ i, g i ∈ S) ∧ Ordinary g ψ

def REGS (T S : Set Register) : Prop := ∀ ψ ∈ T, FromSet S ψ

def MREGS (T S : Set Register) : Prop :=
  REGS T S ∧ ∀ U : Set Register, REGS T U → Cardinal.mk S ≤ Cardinal.mk U

def ThreeQubits : Set Register :=
  range (fun ψ : Vectors Bool Bool Bool => wire ψ.val ψ.property)

def Supported (g : Fin k → Register) (d : Overlap) : Prop :=
  ∃ z, evalRates measureE g z = fun p => measureE p (family d)

theorem net_supported {g : Fin k → Register} {d : Overlap} {z : Fin k → ℝ}
    (h : NetTwoSided g (family d) z) : Supported g d :=
  ⟨z,funext fun p => (equation20_net h p).symm⟩

/-- A change of list aggregates all coefficients of the same entry. -/
theorem supported_sublist {l : ℕ} {g : Fin k → Register} {a : Fin l → Register}
    {d : Overlap} (ha : ∀ i, a i ∈ range g) (h : Supported a d) : Supported g d := by
  choose j hj using ha
  obtain ⟨z,hz⟩ := h
  refine ⟨fun i => ∑ t, if i = j t then z t else 0,?_⟩
  rw [← hz]
  ext p
  change (∑ i, (∑ t, if i = j t then z t else 0) * measureE p (g i)) =
    ∑ t, z t * measureE p (a t)
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp [hj]

theorem supported_count (g : Fin k → Register) :
    Finite {d // Supported g d} ∧ Nat.card {d // Supported g d} ≤ k := by
  let I := {d // Supported g d}
  have hs (i : I) : ∃ z, evalRates measureE g z = fun p => measureE p (family i.val) :=
    i.property
  choose z hz using hs
  have hi : LinearIndependent ℝ z := by
    apply LinearIndependent.of_comp (evalRates measureE g)
    rw [show evalRates measureE g ∘ z =
        (fun d p => measureE p (family d)) ∘ (Subtype.val : I → Overlap) from funext hz]
    exact measure_independent.comp _ Subtype.val_injective
  let : Finite I := hi.finite
  let := Fintype.ofFinite I
  refine ⟨inferInstance, ?_⟩
  simpa only [Nat.card_eq_fintype_card,Module.finrank_pi,Fintype.card_fin] using
    hi.fintype_card_le_finrank

theorem supported_miss (g : Fin k → Register) :
    ∃ i : Fin (k+1), ¬ Supported g (testPoint i) := by
  by_contra! h
  obtain ⟨hf,hk⟩ := supported_count g
  let I := {d // Supported g d}
  let f : Fin (k+1) → I := fun i => ⟨testPoint i,h i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hh : ((i.val:ℝ) + 1) / ((k:ℝ) + 2) = ((j.val:ℝ) + 1) / ((k:ℝ) + 2) :=
      congrArg (fun z : I => z.val.val) hij
    have he := add_right_cancel (div_left_inj' (by positivity : (k:ℝ)+2 ≠ 0) |>.mp hh)
    exact Fin.ext (by exact_mod_cast he)
  have hc := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hc
  exact (Nat.not_succ_le_self k) (hc.trans hk)

theorem net_count (g : Fin k → Register) :
    Finite {d // ∃ z, NetTwoSided g (family d) z} ∧
    Nat.card {d // ∃ z, NetTwoSided g (family d) z} ≤ k := by
  obtain ⟨hf,hk⟩ := supported_count g
  let f : {d // ∃ z, NetTwoSided g (family d) z} → {d // Supported g d} :=
    fun i => ⟨i.val,i.property.elim fun _ h => net_supported h⟩
  have hi : Function.Injective f := fun _ _ e => Subtype.ext
    (congrArg (fun i : {d // Supported g d} => i.val) e)
  exact ⟨Finite.of_injective f hi,(Nat.card_le_card_of_injective f hi).trans hk⟩

theorem missed_net (g : Fin k → Register) :
    ∃ i : Fin (k+1), ¬ ∃ z, NetTwoSided g (family (testPoint i)) z := by
  obtain ⟨i,hi⟩ := supported_miss g
  exact ⟨i,fun h => hi (h.elim fun _ hz => net_supported hz)⟩

theorem no_finite_regs {S : Set Register} (hs : S.Finite) : ¬ REGS ThreeQubits S := by
  intro h
  let := hs.fintype
  let e := Fintype.equivFin S
  let g (i) := (e.symm i).val
  obtain ⟨i,hi⟩ := supported_miss g
  let d := testPoint i
  have hd : family d ∈ ThreeQubits := ⟨⟨records d,records_unit d.property⟩,rfl⟩
  obtain ⟨l,a,ha,ho⟩ := h _ hd
  obtain ⟨z,hz⟩ := ordinary_net ho
  apply hi
  apply supported_sublist _ (net_supported hz)
  intro t
  exact ⟨e ⟨a t,ha t⟩,congrArg Subtype.val (e.symm_apply_apply _)⟩

end Mregs
