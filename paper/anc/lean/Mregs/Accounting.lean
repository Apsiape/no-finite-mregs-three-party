import Mregs.Foundation

/-! The operational accounting argument. Addition denotes a tensor product modulo
regrouping at the parties. The arrow records a sequence of finite pure-branch
approximants. Its error is the mean **squared** pure trace distance to the
whole ideal output, i.e. one minus its squared fidelity. -/
noncomputable section
open Filter Topology

namespace Mregs

structure Ensemble (S : Type*) where
  n : ℕ
  w : Fin n → ℝ
  state : Fin n → S
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

structure Scenario (S : Type*) [AddCommMonoid S] where
  size : S →+ ℝ
  positive : ∀ x, 0 ≤ size x
  dist : S → S → ℝ
  pair : Fin 3 → S
  permits : S → Ensemble S → Prop

variable {S : Type*} [AddCommMonoid S] {k : ℕ}

def bundle (g : Fin k → S) (a : Fin k → ℕ) : S := ∑ i, a i • g i

def value (v : Fin k → ℝ) (a : Fin k → ℝ) : ℝ := ∑ i, a i * v i

def Rates (n : ℕ → ℕ) (a : ℕ → Fin k → ℕ) (x : Fin k → ℝ) : Prop :=
  ∀ i, Tendsto (fun j => (a j i : ℝ) / n j) atTop (𝓝 (x i))

/-- The auxiliary qubit pairs are paid separately on each of the three links. -/
def Arrow (T : Scenario S) (n : ℕ → ℕ) (src dst : ℕ → S) : Prop :=
  ∃ (q : ℕ → Fin 3 → ℕ) (o : ℕ → Ensemble S),
    Rates n q 0 ∧ (∀ j, T.permits (src j + bundle T.pair (q j)) (o j)) ∧
    (∀ j i, T.size ((o j).state i) = T.size (dst j)) ∧
    Tendsto (fun j => ∑ i, (o j).w i * T.dist ((o j).state i) (dst j) ^ 2) atTop (𝓝 0)

/-- Separate indices, block sizes and roundings, common first-order rates. -/
def Exchange (T : Scenario S) (g : Fin k → S) (ψ : S) (x y : Fin k → ℝ) : Prop :=
  (0 ≤ x ∧ 0 ≤ y) ∧
  (∃ (n : ℕ → ℕ) (a b : ℕ → Fin k → ℕ),
    Tendsto n atTop atTop ∧ Rates n a x ∧ Rates n b y ∧
    Arrow T n (fun j => n j • ψ + bundle g (b j)) (fun j => bundle g (a j))) ∧
  (∃ (m : ℕ → ℕ) (a b : ℕ → Fin k → ℕ),
    Tendsto m atTop atTop ∧ Rates m a x ∧ Rates m b y ∧
    Arrow T m (fun j => bundle g (a j)) (fun j => m j • ψ + bundle g (b j)))

def Generates (T : Scenario S) (g : Fin k → S) (ψ : S) : Prop := ∃ x y, Exchange T g ψ x y

/-- The normalization and uniform modulus used in Sections 3 and 7. -/
structure Good (T : Scenario S) (E : S →+ ℝ) : Prop where
  bounds : ∀ x, 0 ≤ E x ∧ E x ≤ T.size x
  average : ∀ x o, T.permits x o → ∑ i, o.w i * E (o.state i) ≤ E x
  continuous : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y, T.size x = T.size y → (T.dist x y) ^ 2 < δ →
      |E y - E x| ≤ ε * (1 + T.size y)

variable {T : Scenario S} {E : S →+ ℝ} {n : ℕ → ℕ}

theorem output_bound (hE : Good T E) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x y : S) (o : Ensemble S), T.permits x o →
    (∀ i, T.size (o.state i) = T.size y) →
    E y ≤ E x + (ε + (∑ i, o.w i * T.dist (o.state i) y ^ 2) / δ) * (1 + T.size y) := by
  obtain ⟨δ, hd, hc⟩ := hE.continuous ε he
  refine ⟨δ, hd, ?_⟩
  intro x y o hp hs
  have hi (i : Fin o.n) : o.w i * E y ≤ o.w i * E (o.state i) +
      (o.w i * ε + (o.w i * T.dist (o.state i) y ^ 2) / δ) * (1 + T.size y) := by
    have hy := T.positive y
    have hw := o.nonneg i
    have hb : E y - E (o.state i) ≤
        (ε + T.dist (o.state i) y ^ 2 / δ) * (1 + T.size y) := by
      by_cases ht : T.dist (o.state i) y ^ 2 < δ
      · exact (le_abs_self _).trans ((hc _ _ (hs i) ht).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
      · have ht' := (one_le_div hd).mpr (le_of_not_gt ht)
        have hz := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ ε +
          T.dist (o.state i) y ^ 2 / δ by linarith) (show 0 ≤ 1 + T.size y by positivity)
        linarith [(hE.bounds y).2, (hE.bounds (o.state i)).1]
    simp only [div_eq_mul_inv] at hb ⊢
    linarith only [mul_le_mul_of_nonneg_left hb hw]
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.sum_mul, o.total, one_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_add_distrib, ← Finset.sum_mul, o.total, one_mul, ← Finset.sum_div] at hall
  exact hall.trans (add_le_add (hE.average x o hp) le_rfl)


theorem bundle_limit {a : ℕ → Fin k → ℕ} {x : Fin k → ℝ} (ha : Rates n a x)
    (E : S →+ ℝ) (g : Fin k → S) :
    Tendsto (fun j => E (bundle g (a j)) / (n j : ℝ)) atTop (𝓝 (value (E ∘ g) x)) := by
  have h : Tendsto (fun j => ∑ i, ((a j i : ℝ) / n j) * E (g i)) atTop
      (𝓝 (∑ i, x i * E (g i))) :=
    tendsto_finsetSum _ (fun i _ => (ha i).mul_const _)
  apply h.congr
  intro j
  simp only [bundle, map_sum, map_nsmul, nsmul_eq_mul, Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem combined_limit {a : ℕ → Fin k → ℕ} {x : Fin k → ℝ} (hn : Tendsto n atTop atTop)
    (ha : Rates n a x) (E : S →+ ℝ) (g : Fin k → S) (ψ : S) :
    Tendsto (fun j => E (n j • ψ + bundle g (a j)) / (n j : ℝ)) atTop
      (𝓝 (E ψ + value (E ∘ g) x)) := by
  apply ((tendsto_const_nhds (x := E ψ)).add (bundle_limit ha E g)).congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
  change 0 < n j at hj
  have hj' : (n j : ℝ) ≠ 0 := by positivity
  rw [map_add, map_nsmul, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hj']

theorem arrow_limit {src dst : ℕ → S} {a b l : ℝ} (hE : Good T E)
    (hn : Tendsto n atTop atTop) (hop : Arrow T n src dst)
    (hi : Tendsto (fun j => E (src j) / (n j : ℝ)) atTop (𝓝 a))
    (ho : Tendsto (fun j => E (dst j) / (n j : ℝ)) atTop (𝓝 b))
    (hd : Tendsto (fun j => T.size (dst j) / (n j : ℝ)) atTop (𝓝 l)) : b ≤ a := by
  obtain ⟨q,o,hq,hp,hs,hf⟩ := hop
  have hq' := bundle_limit hq E T.pair
  simp only [value, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hq'
  have hdim := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.comp hn : Tendsto (fun j => (n j : ℝ)) atTop atTop)
  have main (ε : ℝ) (he : 0 < ε) : b ≤ a + ε * l := by
    obtain ⟨δ,hδ,h⟩ := output_bound hE he
    have ht := (hi.add hq').add (((tendsto_const_nhds (x := ε)).add
      (hf.div_const δ)).mul (hdim.add hd))
    simp only [zero_div, add_zero, zero_add] at ht
    apply le_of_tendsto_of_tendsto ho ht
    filter_upwards with j
    have v := div_le_div_of_nonneg_right (h _ _ _ (hp j) (hs j))
      (Nat.cast_nonneg (α := ℝ) (n j))
    rw [map_add] at v
    simp only [Function.comp_apply]
    convert v using 1
    ring
  have hh : Tendsto (fun ε : ℝ => a + ε * l) (𝓝[>] 0) (𝓝 (a + 0 * l)) :=
    tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.mul_const _)
  rw [zero_mul, add_zero] at hh
  exact ge_of_tendsto hh (eventually_mem_nhdsWithin.mono (fun ε he => main ε he))

/-- Analogue of (20) with a fully additive measure and convergent gross rates. -/
theorem balance {g : Fin k → S} {ψ : S} {x y : Fin k → ℝ} (hE : Good T E)
    (h : Exchange T g ψ x y) : E ψ = value (E ∘ g) (x - y) := by
  obtain ⟨_, ⟨n,a,b,hn,ha,hb,hf⟩, ⟨m,c,d,hm,hc,hd,hr⟩⟩ := h
  have f := arrow_limit hE hn hf (combined_limit hn hb E g ψ)
    (bundle_limit ha E g) (bundle_limit ha T.size g)
  have r := arrow_limit hE hm hr (bundle_limit hc E g)
    (combined_limit hm hd E g ψ) (combined_limit hm hd T.size g ψ)
  have eq : value (E ∘ g) (x-y) = value (E ∘ g) x - value (E ∘ g) y := by
    simp only [value, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [eq]
  linarith

def evalRates {P : Type} (E : P → S →+ ℝ) (g : Fin k → S) :
    (Fin k → ℝ) →ₗ[ℝ] (P → ℝ) where
  toFun x p := value (E p ∘ g) x
  map_add' x y := by ext p; simp [value, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext p; simp [value, Finset.mul_sum, mul_assoc]

/-- Finiteness and a cardinal bound for the entire generated subset. -/
theorem count {P D : Type} (g : Fin k → S) (X : D → S)
    (E : P → S →+ ℝ) (hE : ∀ p, Good T (E p))
    (hi : LinearIndependent ℝ (fun d p => E p (X d))) :
    Finite {d // Generates T g (X d)} ∧ Nat.card {d // Generates T g (X d)} ≤ k := by
  let I := {d // Generates T g (X d)}
  have hs (i : I) : ∃ z, evalRates E g z = fun p => E p (X i.val) := by
    obtain ⟨x,y,hxy⟩ := i.property
    exact ⟨x-y, funext fun p => (balance (hE p) hxy).symm⟩
  choose z hz using hs
  have hz' : LinearIndependent ℝ z := by
    apply LinearIndependent.of_comp (evalRates E g)
    rw [show evalRates E g ∘ z = (fun d p => E p (X d)) ∘ (Subtype.val : I → D) from funext hz]
    exact hi.comp _ Subtype.val_injective
  let : Finite I := hz'.finite
  let := Fintype.ofFinite I
  refine ⟨inferInstance, ?_⟩
  simpa only [Nat.card_eq_fintype_card, Module.finrank_pi, Fintype.card_fin] using
    hz'.fintype_card_le_finrank


/-- Passing to a diagonal sequence for arrows in the closure of finite
instruments. The tolerance at a given block can be arbitrarily small. -/
theorem closure_arrow {src dst : ℕ → S} {q : ℕ → Fin 3 → ℕ} {err : ℕ → ℝ}
    (hcost : Rates n q 0) (he : Tendsto err atTop (𝓝 0))
    (h : ∀ j, ∀ η : ℝ, 0 < η → ∃ o : Ensemble S,
      T.permits (src j + bundle T.pair (q j)) o ∧
      (∀ i, T.size (o.state i) = T.size (dst j)) ∧
      ∑ i, o.w i * T.dist (o.state i) (dst j) ^ 2 ≤ err j + η) :
    Arrow T n src dst := by
  have ha (j : ℕ) := h j (1 / ((j : ℝ) + 1)) (by positivity)
  choose o hp hs ht using ha
  refine ⟨q,o,hcost,hp,hs,?_⟩
  have hv : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun i => le_add_of_nonneg_right
      (by norm_num : (0 : ℝ) ≤ 1)) tendsto_natCast_atTop_atTop)
  have hu := he.add hv
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun j => Finset.sum_nonneg fun i _ => mul_nonneg ((o j).nonneg i) (sq_nonneg _)) ht

end Mregs
