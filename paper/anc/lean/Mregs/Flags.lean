import Mregs.TraceNorm

/-! In a finite classical record each flag specifies its own three
dimensions. A terminal branch may also be omitted, as when only a
finite selection of events in a general instrument is requested. -/
noncomputable section
open Matrix Real Set Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

abbrev Format := ℕ × ℕ × ℕ
abbrev PureAt (d : Format) := Vectors (Fin d.1) (Fin d.2.1) (Fin d.2.2)
abbrev Block (d : Format) := Joint (Fin d.1) (Fin d.2.1) (Fin d.2.2)
def tripleAt {d : Format} (v : PureAt d) := wire v.val v.property

/-- A real linear test on the matrix of a flag. Its value on a pure
state is bounded above by the measure in this format. -/
abbrev Minorant (p : Parameter) (d : Format) := {D : Block d //
  (∀ v : PureAt d, expect D (ket v.val) ≤ readE p v) ∧
  ∃ c : ℝ, 0 ≤ c ∧ ∀ T : Block d, T.IsHermitian → |expect D T| ≤ c * halfTrace T}

variable {G : Type} [Fintype G] [DecidableEq G] {s : G → Format}

abbrev Flagged (s : G → Format) := (j : G) → Block (s j)
abbrev Device (A B C : Type) (s : G → Format) := Joint A B C →ₗ[ℝ] Flagged s

/-- Adaptive CP instruments. Every reported branch has the format of
its own label. Unreported branches contribute zero to the subinstrument. -/
inductive FlagCircuit {G : Type} [DecidableEq G] (s : G → Format) :
    {A B C : Type} → [Fintype A] → [Fintype B] → [Fintype C] →
    [DecidableEq A] → [DecidableEq B] → [DecidableEq C] → Device A B C s → Prop where
  | done (j : G) {N : Device (Fin (s j).1) (Fin (s j).2.1) (Fin (s j).2.2) s}
      (h : ∀ T, N T = Pi.single j T) : FlagCircuit s N
  | drop {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
      [DecidableEq A] [DecidableEq B] [DecidableEq C] : FlagCircuit s (0 : Device A B C s)
  | applyA {A B C D J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {N : Device A B C s} (Φ : J → Channel A D) (h : Operation Φ)
      (L : J → Device D B C s) (sub : ∀ j, FlagCircuit s (L j))
      (he : ∀ T, N T = ∑ j, L j (onA (Φ j) T)) : FlagCircuit s N
  | applyB {A B C D J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {N : Device A B C s} (Φ : J → Channel B D) (h : Operation Φ)
      (L : J → Device A D C s) (sub : ∀ j, FlagCircuit s (L j))
      (he : ∀ T, N T = ∑ j, L j (onB (Φ j) T)) : FlagCircuit s N
  | applyC {A B C D J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
      {N : Device A B C s} (Φ : J → Channel C D) (h : Operation Φ)
      (L : J → Device A B D s) (sub : ∀ j, FlagCircuit s (L j))
      (he : ∀ T, N T = ∑ j, L j (onC (Φ j) T)) : FlagCircuit s N

def flagScore {p : Parameter} (D : ∀ j, Minorant p (s j)) (M : Flagged s) :=
  ∑ j, expect (D j).val (M j)

def FlagBound (x : Register) (M : Flagged s) : Prop :=
  (∀ j, (M j).PosSemidef) ∧ ∀ (p : Parameter) (D : ∀ j, Minorant p (s j)),
    flagScore D M ≤ measureE p x

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {x : Register}

omit [DecidableEq G] in
theorem flag_mix {u : I → Register} {w : I → ℝ} {M : I → Flagged s}
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (h : LocalMove w x u)
    (ho : ∀ i, FlagBound (u i) (M i)) : FlagBound x (∑ i, w i • M i) := by
  constructor
  · intro j
    rw [Finset.sum_apply]
    exact posSemidef_sum _ fun i _ => ((ho i).1 j).smul (hw i)
  · intro p L
    apply le_trans _ (move_measure p hw ht h)
    simp only [flagScore,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((ho i).2 p L) (hw i)

omit [DecidableEq G] in
theorem flag_fork (x : Register) (T : J → Joint A B C) (V : J × I → Triple A B C)
    (hs : (∑ j, (T j).trace).re = 1)
    (hr : ∀ j, T j = ∑ i, ket (V (j,i)))
    (hm : ∀ (φ : J × I → Triple A B C) (h : ∀ i, unitVec (φ i)),
      (∀ i, V i = √(born (V i)) • φ i) →
      LocalMove (fun i => born (V i)) x (fun i => wire (φ i) (h i)))
    (N : J → Device A B C s)
    (hn : ∀ j (ψ : Triple A B C) (h : unitVec ψ), FlagBound (wire ψ h) (N j (ket ψ))) :
    FlagBound x (∑ j, N j (T j)) := by
  have ht : ∑ i, born (V i) = 1 := by
    simpa only [hr,trace_sum,Complex.re_sum,born,Fintype.sum_prod_type] using hs
  obtain ⟨φ,h,hv⟩ := normalize_branches ht
  have he : ∑ j, N j (T j) = ∑ i : J × I, born (V i) • N i.1 (ket (φ i)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [hr,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_smul,← ket_scale (born_nonneg (V (j,i)))]
    have hu : V (j,i) = ((√(born (V (j,i)))) : ℂ) • φ (j,i) := by
      apply Eq.trans (hv _)
      ext; simp [Complex.real_smul]
    exact congrArg (fun m => N j (ket m)) hu
  rw [he]
  exact flag_mix (fun i => born_nonneg _) ht (hm φ h hv) (fun i => hn i.1 _ (h i))


omit [DecidableEq G] in
theorem flagA {ψ : Triple A B C} (h : unitVec ψ) {Φ : J → Channel A D} (hop : Operation Φ)
    (N : J → Device D B C s)
    (hn : ∀ j (φ : Triple D B C) (g : unitVec φ), FlagBound (wire φ g) (N j (ket φ))) :
    FlagBound (wire ψ h) (∑ j, N j (onA (Φ j) (ket ψ))) := by
  obtain ⟨K,hK,he⟩ := operation_kraus hop
  refine flag_fork _ _ (fun i => leftAct (K i) * ψ) ?_ (fun j => liftA ψ (he j)) ?_ N hn
  · rw [trace_onA hop]; exact (whole_state h).tr
  · intro φ g hg
    exact .first _ hK h g hg

omit [DecidableEq G] in
theorem flagB {ψ : Triple A B C} (h : unitVec ψ) {Φ : J → Channel B D} (hop : Operation Φ)
    (N : J → Device A D C s)
    (hn : ∀ j (φ : Triple A D C) (g : unitVec φ), FlagBound (wire φ g) (N j (ket φ))) :
    FlagBound (wire ψ h) (∑ j, N j (onB (Φ j) (ket ψ))) := by
  obtain ⟨K,hK,he⟩ := operation_kraus hop
  refine flag_fork _ _ (fun i => rightAct (K i) * ψ) ?_ (fun j => liftB ψ (he j)) ?_ N hn
  · rw [trace_onB hop]; exact (whole_state h).tr
  · intro φ g hg
    exact .second _ hK h g hg

omit [DecidableEq G] in
theorem flagC {ψ : Triple A B C} (h : unitVec ψ) {Φ : J → Channel C D} (hop : Operation Φ)
    (N : J → Device A B D s)
    (hn : ∀ j (φ : Triple A B D) (g : unitVec φ), FlagBound (wire φ g) (N j (ket φ))) :
    FlagBound (wire ψ h) (∑ j, N j (onC (Φ j) (ket ψ))) := by
  obtain ⟨K,hK,he⟩ := operation_kraus hop
  refine flag_fork _ _ (fun i => ψ * (conjug (K i))ᴴ) ?_ (fun j => liftC ψ (he j)) ?_ N hn
  · rw [trace_onC hop]; exact (whole_state h).tr
  · intro φ g hg
    exact .third _ (conjug_complete hK) h g hg


theorem flag_circuit {N : Device A B C s} (hc : FlagCircuit s N) :
    ∀ (ψ : Triple A B C) (h : unitVec ψ), FlagBound (wire ψ h) (N (ket ψ)) := by
  induction hc with
  | done j he =>
    intro ψ h
    rw [he]
    constructor
    · intro i
      by_cases hij : i = j
      · subst i; rw [Pi.single_eq_same]; exact ket_ps _
      rw [Pi.single_eq_of_ne hij]; exact .zero
    · intro p L
      rw [flagScore,Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]
        exact (L j).property.1 ⟨ψ,h⟩
      · intro i _ hij
        rw [Pi.single_eq_of_ne hij,map_zero]
      · simp
  | drop =>
    intro ψ h
    rw [LinearMap.zero_apply]
    refine ⟨fun _ => .zero,fun p L => ?_⟩
    simpa [flagScore] using (measure_bounds p (wire ψ h)).1
  | applyA Φ hΦ L _ he ih =>
    intro ψ h
    rw [he]
    exact flagA h hΦ L ih
  | applyB Φ hΦ L _ he ih =>
    intro ψ h
    rw [he]
    exact flagB h hΦ L ih
  | applyC Φ hΦ L _ he ih =>
    intro ψ h
    rw [he]
    exact flagC h hΦ L ih

/-- Trace closure for all requested blocks simultaneously. -/
def FlagLimit (x : Register) (M : Flagged s) : Prop :=
  (∀ j, (M j).PosSemidef) ∧ ∀ η : ℝ, 0 < η →
    ∃ (u : Input) (_ : reg u = x) (N : Device u.A u.B u.C s),
      FlagCircuit s N ∧ ∀ j, halfTrace (M j - N (ket u.ψ) j) ≤ η

theorem flag_limit_bound {M : Flagged s} (h : FlagLimit x M) : FlagBound x M := by
  refine ⟨h.1,fun p L => ?_⟩
  choose c hc hL using fun j => (L j).property.2
  have hh (η : ℝ) (he : 0 < η) : flagScore L M ≤ measureE p x + (∑ j, c j) * η := by
    obtain ⟨u,rfl,N,hn,hm⟩ := h.2 η he
    have hb := flag_circuit hn u.ψ u.unit
    apply le_trans _ (add_le_add (hb.2 p L) le_rfl)
    rw [flagScore,flagScore,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have hd := (h.1 j).isHermitian.sub (hb.1 j).isHermitian
    have hv := (le_abs_self _).trans ((hL j _ hd).trans
      (mul_le_mul_of_nonneg_left (hm j) (hc j)))
    rw [map_sub] at hv
    exact sub_le_iff_le_add'.mp hv
  have ht : Tendsto (fun t : ℝ => measureE p x + (∑ j, c j) * t) (𝓝[>] 0)
      (𝓝 (measureE p x + (∑ j, c j) * 0)) :=
    tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.const_mul _)
  rw [mul_zero,add_zero] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t ht => hh t ht)

end Mregs
