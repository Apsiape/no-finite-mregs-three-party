import Mregs.Tests
import Mregs.Repertoire

/-! Boundary cases. The identity gives ordinary generation and a genuine
pure law for every format. A list of distinct family members attains
the bound, including the empty list. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace Mregs

theorem flag_exact {G : Type} [Fintype G] [DecidableEq G] {s : G → Format}
    {d : Format} (v : PureAt d)
    {N : Device (Fin d.1) (Fin d.2.1) (Fin d.2.2) s} (hc : FlagCircuit s N) :
    FlagLimit (tripleAt v) (N (ket v.val)) := by
  refine ⟨(flag_circuit hc v.val v.property).1,fun η he =>
    ⟨pack v.val v.property,rfl,N,hc,fun j => ?_⟩⟩
  change halfTrace (N (ket v.val) j - N (ket v.val) j) ≤ η
  rw [sub_self,half_zero]
  exact he.le

theorem identity_law (y : PureOutput) :
    GeneralLOCC (outputReg y) (Measure.dirac ()) (fun _ : Unit => y) := by
  classical
  refine ⟨fun d => measurableSet_eq_fun measurable_const measurable_const,
    fun _ _ => measurable_const,?_⟩
  intro G _ _ s B _ hd hs
  by_cases hu : ∃ j, () ∈ B j
  · obtain ⟨j,hj⟩ := hu
    obtain ⟨d,v⟩ := y
    have he : d = s j := hs j () hj
    subst d
    let N := LinearMap.single ℝ (fun i => Block (s i)) j
    refine ⟨_,flag_exact v (N := N) (.done j (fun _ => rfl)),fun i D =>
      ⟨(integrable_const _).integrableOn,?_⟩⟩
    by_cases hi : i = j
    · subst i
      rw [restrict_dirac,ite_eq_left hj,integral_dirac,observation_same]
      simp [N]
    · have hn : () ∉ B i := disjoint_left.mp (hd (Ne.symm hi)) hj
      rw [restrict_dirac,ite_eq_right hn,integral_zero_measure]
      simp [N,Pi.single_eq_of_ne hi]
  · push Not at hu
    refine ⟨0,flag_exact y.2 (s := s) .drop,fun i D =>
      ⟨(integrable_const _).integrableOn,?_⟩⟩
    rw [restrict_dirac,ite_eq_right (hu i),integral_zero_measure]
    simp

theorem identity_generates (T : Set Register) : REGS T T := by
  intro ψ hψ
  let g : Fin 1 → Register := fun _ => ψ
  let a (n : ℕ) (_ : Fin 1) := n
  have hr : Rates id a 1 := by
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [a,div_self (show (n : ℝ) ≠ 0 by positivity)]
  have hz : Rates (k := 1) id 0 0 := by
    intro i
    simp only [Pi.zero_apply,Nat.cast_zero,zero_div]; exact tendsto_const_nhds
  have hl : NetLeg id a 0 1 := by simpa using rates_net tendsto_id hr hz
  have ht (n : ℕ) : n • ψ = bundle g (a n) := by simp [bundle,a,g]
  exact ⟨1,g,fun _ => hψ,1,⟨id,a,hl,identity_arrow _ ht⟩,
    ⟨id,a,hl,identity_arrow _ (fun n => (ht n).symm)⟩⟩

theorem family_injective : Function.Injective family := by
  intro i j hij
  exact measure_independent.injective (funext fun p => congrArg (measureE p) hij)

theorem sharp_net {k : ℕ} (d : Fin k → Overlap) (h : Function.Injective d) :
    Nat.card {e // ∃ z, NetTwoSided (family ∘ d) (family e) z} = k := by
  obtain ⟨hf,hu⟩ := net_count (family ∘ d)
  let I := {e // ∃ z, NetTwoSided (family ∘ d) (family e) z}
  let f : Fin k → I := fun i => ⟨d i,listed_net (family ∘ d) i⟩
  have hi : Function.Injective f := fun _ _ e => h (congrArg (fun a : I => a.val) e)
  have hl := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hl
  exact le_antisymm hu hl


/-- Arbitrary bounded borrowing on each leg, with no gross limits. -/
theorem idle_loans (ψ : Register) (n m a b : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hm : Tendsto m atTop atTop) (ha : BddAbove (range fun j => (a j : ℝ) / n j))
    (hb : BddAbove (range fun j => (b j : ℝ) / m j)) :
    NetTwoSided (fun _ : Fin 1 => ψ) ψ 1 := by
  have leg (r c : ℕ → ℕ) (hr : Tendsto r atTop atTop)
      (hc : BddAbove (range fun j => (c j : ℝ) / r j)) :
      NetLeg (k := 1) r (fun j _ => r j + c j) (fun j _ => c j) 1 := by
    obtain ⟨C,hC⟩ := hc
    refine ⟨hr,fun i => ⟨1+C,?_⟩,fun _ => ⟨C,hC⟩,fun i => ?_⟩
    · rintro _ ⟨j,rfl⟩
      simp only [Nat.cast_add,add_div]
      exact add_le_add (div_self_le_one _) (hC (mem_range_self j))
    · apply tendsto_const_nhds.congr'
      filter_upwards [hr.eventually (eventually_gt_atTop 0)] with j hj
      change 0 < r j at hj
      simp [div_self (show (r j:ℝ) ≠ 0 by positivity)]
  refine ⟨⟨n,_,_,leg n a hn ha,identity_arrow _ ?_⟩,
          ⟨m,_,_,leg m b hm hb,identity_arrow _ ?_⟩⟩ <;> intro j <;> simp [bundle,add_smul]

/-- Borrow one copy of the first entry and produce one of the second. -/
theorem negative_rate (ψ : Register) :
    NetTwoSided ![ψ,ψ+ψ] ψ ![-1,1] := by
  let a (n : ℕ) := ![0,n]
  let b (n : ℕ) := ![n,0]
  have ha : Rates id a ![0,1] := by
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    fin_cases i <;> simp [a,div_self (show (n:ℝ) ≠ 0 by positivity)]
  have hb : Rates id b ![1,0] := by
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    fin_cases i <;> simp [b,div_self (show (n:ℝ) ≠ 0 by positivity)]
  have hl := rates_net tendsto_id ha hb
  rw [show (![0,1] - ![1,0] : Fin 2 → ℝ) = ![-1,1] by ext i; fin_cases i <;> simp] at hl
  have he (n : ℕ) : id n • ψ + bundle ![ψ,ψ+ψ] (b n) = bundle ![ψ,ψ+ψ] (a n) := by
    simp [bundle,a,b,Fin.sum_univ_succ,smul_add]
  exact ⟨⟨id,a,b,hl,identity_arrow _ he⟩,⟨id,a,b,hl,identity_arrow _ (fun n => (he n).symm)⟩⟩

end Mregs
