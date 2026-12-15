import Mregs.ChannelCount

/-! Non-vacuity and sharpness. An identity channel exactly realizes a
matching product. A listed state is available at unit rate. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem half_zero (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    halfTrace (0 : Op A B) = 0 := by
  have hz := isHermitian_zero (n := A × B) (α := ℂ)
  rw [halfTrace,dite_eq_left hz]
  have hs : spect hz.eigenvectorUnitary hz.eigenvalues = 0 := by
    rw [spect_eq]; exact hz.spectral_theorem.symm
  have hv (i) : hz.eigenvalues i = 0 := by
    rw [← spect_probs hz.eigenvectorUnitary hz.eigenvalues i,hs]
    simp [expect]
  simp only [hv,abs_zero,Finset.sum_const_zero,zero_div]

theorem idle (x : Input) : ChannelLimit 0 (reg x) x (ket x.ψ) := by
  let N : Processor x.A x.B x.C Unit x.A x.B x.C :=
    {toFun := fun T _ => T, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  refine ⟨whole_state x.unit,fun η hη => ⟨x,rfl,N,.done () ?_,?_⟩⟩
  · intro T
    funext j
    simp [N,mark]
  · change halfTrace (ket x.ψ - ket x.ψ) ≤ η
    rw [sub_self,half_zero]
    exact hη.le

open Filter Topology in
theorem identity_arrow (n : ℕ → ℕ) {x y : ℕ → Register} (h : ∀ i, x i = y i) :
    ChannelArrow n x y := by
  choose t ht using fun i => (Quotient.exists_rep (x i) : ∃ z : Input, reg z = x i)
  refine ⟨fun _ => 0,t,fun i => ket (t i).ψ,?_,?_,?_⟩
  · simp
  · exact fun i => ⟨(ht i).trans (h i),ht i ▸ idle (t i)⟩
  · simp only [sub_self,half_zero]; exact tendsto_const_nhds

open Filter Topology in
theorem listed {k : ℕ} (g : Fin k → Register) (i : Fin k) :
    ∃ x y, TwoSided g (g i) x y := by
  let x : Fin k → ℝ := fun l => if l = i then 1 else 0
  let a : ℕ → Fin k → ℕ := fun n l => if l = i then n else 0
  have ha : Rates id a x := by
    intro l
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [a,x,ite_div,div_self (show (n:ℝ) ≠ 0 by positivity)]
  have hb : Rates (k := k) id 0 0 := by
    intro l
    simp only [Pi.zero_apply,Nat.cast_zero,zero_div]; exact tendsto_const_nhds
  have he (n : ℕ) : id n • g i + bundle g 0 = bundle g (a n) := by
    simp [bundle,a,ite_smul]
  exact ⟨x,0,⟨fun j => by change 0 ≤ x j; unfold x; split <;> norm_num,le_rfl⟩,
    ⟨id,a,0,tendsto_id,ha,hb,identity_arrow _ he⟩,
    ⟨id,a,0,tendsto_id,ha,hb,identity_arrow _ (fun n => (he n).symm)⟩⟩

end Mregs
