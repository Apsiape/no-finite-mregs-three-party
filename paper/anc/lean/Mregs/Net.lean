import Mregs.Identity

/-! Signed rates, v2.0.0, (2), p. 2. Gross limits will be selected separately
on the two legs and eliminated before the inequalities are combined. -/
noncomputable section
open Filter Topology Set
namespace Mregs

variable {k : ℕ}

def GrossBound (n : ℕ → ℕ) (a : ℕ → Fin k → ℕ) : Prop :=
  ∀ i, BddAbove (range (fun j => (a j i : ℝ) / n j))

def NetLeg (n : ℕ → ℕ) (a b : ℕ → Fin k → ℕ) (z : Fin k → ℝ) : Prop :=
  Tendsto n atTop atTop ∧ GrossBound n a ∧ GrossBound n b ∧
  ∀ i, Tendsto (fun j => ((a j i : ℝ) - b j i) / n j) atTop (𝓝 (z i))

def NetTwoSided (g : Fin k → Register) (ψ : Register) (z : Fin k → ℝ) : Prop :=
  (∃ n a b, NetLeg n a b z ∧
    ChannelArrow n (fun j => n j • ψ + bundle g (b j)) (fun j => bundle g (a j))) ∧
  (∃ m a b, NetLeg m a b z ∧
    ChannelArrow m (fun j => bundle g (a j)) (fun j => m j • ψ + bundle g (b j)))

theorem rates_net {n : ℕ → ℕ} {a b : ℕ → Fin k → ℕ} {x y : Fin k → ℝ}
    (hn : Tendsto n atTop atTop) (ha : Rates n a x) (hb : Rates n b y) :
    NetLeg n a b (x-y) := by
  refine ⟨hn,fun i => (ha i).bddAbove_range,fun i => (hb i).bddAbove_range,fun i => ?_⟩
  simpa only [Pi.sub_apply, sub_div] using (ha i).sub (hb i)

theorem twoSided_net {g : Fin k → Register} {ψ : Register} {x y : Fin k → ℝ}
    (h : TwoSided g ψ x y) : NetTwoSided g ψ (x-y) := by
  obtain ⟨_,⟨n,a,b,hn,ha,hb,hf⟩,⟨m,c,d,hm,hc,hd,hr⟩⟩ := h
  exact ⟨⟨n,a,b,rates_net hn ha hb,hf⟩,⟨m,c,d,rates_net hm hc hd,hr⟩⟩

theorem gross_subsequence {n : ℕ → ℕ} {a b : ℕ → Fin k → ℕ} {z : Fin k → ℝ}
    (h : NetLeg n a b z) :
    ∃ (r : ℕ → ℕ) (y : Fin k → ℝ), Tendsto r atTop atTop ∧
      Rates (n ∘ r) (a ∘ r) (z+y) ∧ Rates (n ∘ r) (b ∘ r) y := by
  obtain ⟨_,_,hb,hz⟩ := h
  choose c hc using hb
  let u (j : ℕ) (i : Fin k) := (b j i : ℝ) / n j
  have hu : ∀ᶠ j in atTop, u j ∈ Icc 0 c :=
    Eventually.of_forall fun j =>
      ⟨fun i => show (0 : ℝ) ≤ (b j i : ℝ) / n j by positivity,
       fun i => hc i (mem_range_self j)⟩
  obtain ⟨y,_,r,hr,hy⟩ := isCompact_Icc.tendsto_subseq' hu.frequently
  have ht := hr.tendsto_atTop
  have hby : Rates (n ∘ r) (b ∘ r) y := tendsto_pi_nhds.mp hy
  refine ⟨r,y,ht,fun i => ?_,hby⟩
  apply (((hz i).comp ht).add (hby i)).congr
  intro j
  simp only [Function.comp_apply,sub_div,sub_add_cancel]

theorem restrict_arrow {n r : ℕ → ℕ} {src dst : ℕ → Register}
    (h : ChannelArrow n src dst) (hr : Tendsto r atTop atTop) :
    Arrow assisted (n ∘ r) (src ∘ r) (dst ∘ r) := by
  obtain ⟨q,e,hq,he,hf⟩ := channel_arrow h
  exact arrow_bridge ⟨q ∘ r,e ∘ r,hq.comp hr,he.comp hr,fun j => hf (r j)⟩

/-- Analogue of (20) using the global measures for every target. -/
theorem equation20_net {g : Fin k → Register} {ψ : Register} {z : Fin k → ℝ}
    (h : NetTwoSided g ψ z) (p : Parameter) :
    measureE p ψ = ∑ i, z i * measureE p (g i) := by
  obtain ⟨⟨n,a,b,hn,hf⟩,⟨m,c,d,hm,hr⟩⟩ := h
  obtain ⟨r,y,ht,ha,hb⟩ := gross_subsequence hn
  obtain ⟨s,w,hu,hc,hd⟩ := gross_subsequence hm
  have f := arrow_limit (good_E p) (hn.1.comp ht) (restrict_arrow hf ht)
    (combined_limit (hn.1.comp ht) hb (measureE p) g ψ)
    (bundle_limit ha (measureE p) g) (bundle_limit ha assisted.size g)
  have v := arrow_limit (good_E p) (hm.1.comp hu) (restrict_arrow hr hu)
    (bundle_limit hc (measureE p) g) (combined_limit (hm.1.comp hu) hd (measureE p) g ψ)
    (combined_limit (hm.1.comp hu) hd assisted.size g ψ)
  simp only [value,Pi.add_apply,add_mul,Finset.sum_add_distrib,Function.comp_apply] at f v
  exact le_antisymm (le_of_add_le_add_right v) (le_of_add_le_add_right f)

theorem profile_balance {g : Fin k → Register} {d : Overlap} {z : Fin k → ℝ}
    (h : NetTwoSided g (family d) z) (p : Parameter) :
    values d p = ∑ i, z i * measureE p (g i) :=
  (measure_family d p).symm.trans (equation20_net h p)

theorem listed_net (g : Fin k → Register) (i : Fin k) :
    ∃ z, NetTwoSided g (g i) z := by
  obtain ⟨x,y,h⟩ := listed g i
  exact ⟨x-y,twoSided_net h⟩

end Mregs
