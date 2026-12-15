import Mregs.Cost
import Mregs.Certificate

/-! Bell compression on an arbitrary pair of spectator spaces. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

variable {A B : Type} [Fintype A] [Fintype B] {p r e : ℝ}

def slot (b : Bool) (i : A × B) : (Bool × A) × (Bool × B) := ((b,i.1),(b,i.2))

/-- Matrix element in (|00⟩ + e |11⟩)/√2. -/
def clip (e : ℝ) : Op (Bool × A) (Bool × B) →ₗ[ℝ] Op A B where
  toFun T := .of fun i j =>
    (T (slot false i) (slot false j) + e * T (slot false i) (slot true j) +
     e * T (slot true i) (slot false j) + (e:ℂ)^2 * T (slot true i) (slot true j)) / (1+1)
  map_add' T U := by ext; simp only [of_apply,Matrix.add_apply]; ring
  map_smul' a T := by ext; simp only [of_apply,Matrix.smul_apply,RingHom.id_apply,Complex.real_smul]; ring

def compress (p r : ℝ) : Op (Bool × A) (Bool × B) →ₗ[ℝ] Op A B :=
  witness p r 1 • clip 1 + witness p r (-1) • clip (-1)

def mix (a b : ℝ) (M : Matrix (Bool × A) (Bool × B) ℂ) :=
  (a:ℂ) • block M false + (b:ℂ) • block M true

omit [Fintype A] [Fintype B] in
theorem clip_pure (e : ℝ) (M : Matrix (Bool × A) (Bool × B) ℂ) :
    clip e (ket M) = (1/2 : ℝ) • ket (mix 1 e M) := by
  ext i j
  simp only [clip,LinearMap.coe_mk,AddHom.coe_mk,of_apply,slot,ket,vecMulVec_apply,vec,mix,
    block,Matrix.smul_apply,Matrix.add_apply,Pi.star_apply,star_add,star_mul,Complex.real_smul,smul_eq_mul,
    Complex.star_def,Complex.conj_ofReal,Complex.ofReal_one]
  push_cast
  simp only [map_one]
  ring

theorem clip_psd (e : ℝ) {T : Op (Bool × A) (Bool × B)} (h : T.PosSemidef) :
    (clip e T).PosSemidef := by
  obtain ⟨a,ha⟩ := paid_exists 1 h
  clear h
  induction ha with
  | empty => rw [map_zero]; exact .zero
  | pure M => rw [clip_pure]; exact (paid_psd (Paid.pure (p := 1) _)).smul (by norm_num)
  | join _ _ h g => rw [map_add]; exact h.add g
  | weight hw _ h => rw [map_smul]; exact h.smul hw

omit [Fintype A] [Fintype B] in
theorem clip_identity [DecidableEq A] [DecidableEq B] (he : e = 1 ∨ e = -1) :
    clip e (1 : Op (Bool × A) (Bool × B)) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rcases he with rfl|rfl <;>
    simp [clip,slot,one_apply,Prod.mk.injEq] <;> split <;> norm_num

theorem root_weights (hp : p ∈ Ioc (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a^2 + b^2 = diagH p r ∧ 2*a*b = offH p r := by
  let x := witness p r 1
  let y := witness p r (-1)
  have h1 : 0 < x := witness_pos hp.1 hr (.inl rfl)
  have h2 : 0 < y := witness_pos hp.1 hr (.inr rfl)
  have hx : diagH p r + 1 * offH p r = x := eigenvalues hp.1 hr (.inl rfl)
  have hy : diagH p r + (-1) * offH p r = y := eigenvalues hp.1 hr (.inr rfl)
  have hxy : y ≤ x := by linarith [off_nn hp hr]
  refine ⟨(√x+√y)/2,(√x-√y)/2,by positivity,
    div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hxy)) (by norm_num),?_⟩
  constructor <;> linarith only [hx,hy,Real.sq_sqrt h1.le,Real.sq_sqrt h2.le]

omit [Fintype A] [Fintype B] in
theorem compression_pure (hp : 1 < p) (hr : r ∈ Ioo (0 : ℝ) 1)
    {a b : ℝ} (ha : a^2 + b^2 = diagH p r) (hb : 2*a*b = offH p r)
    (M : Matrix (Bool × A) (Bool × B) ℂ) :
    compress p r (ket M) = ket (mix a b M) + ket (mix b a M) := by
  simp only [compress,LinearMap.add_apply,LinearMap.smul_apply,clip_pure,
    ← eigenvalues hp hr (show (1:ℝ) = 1 ∨ 1 = -1 from .inl rfl),
    ← eigenvalues hp hr (show (-1:ℝ) = 1 ∨ -1 = -1 from .inr rfl),← ha,← hb]
  ext i j
  simp only [ket,vecMulVec_apply,vec,mix,Matrix.smul_apply,Matrix.add_apply,Pi.star_apply,
    Complex.real_smul,smul_eq_mul,Complex.star_def,map_add,map_mul,Complex.conj_ofReal]
  push_cast
  ring

theorem sharp_price (hp : p ∈ Ioc (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a^2 + b^2 = diagH p r) (hf : 2*a*b = offH p r)
    (M : Matrix (Bool × A) (Bool × B) ℂ) :
    sch p (mix a b M)^2 + sch p (mix b a M)^2 ≤ sch p M ^ 2 := by
  have hm (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      sch p (mix x y M)^2 ≤ (x * sch p (block M false) + y * sch p (block M true))^2 :=
    pow_le_pow_left₀ (sch_nn _ _) (sch_mix hp.1.le hx hy _ _) 2
  apply le_trans (add_le_add (hm a b ha hb) (hm b a hb ha))
  apply le_trans _ (pinch hp.1.le M)
  apply le_trans _ (form_bound hp hr (sch_nn _ _) (sch_nn _ _))
  rw [form,← he,← hf]
  exact le_of_eq (by ring)

theorem compress_paid (hp : p ∈ Ioc (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1)
    {T : Op (Bool × A) (Bool × B)} {c : ℝ} (h : Paid p T c) :
    ∃ b, Paid p (compress p r T) b ∧ b ≤ c := by
  induction h with
  | empty => rw [map_zero]; exact ⟨0,.empty,le_rfl⟩
  | pure M =>
    obtain ⟨a,b,ha,hb,he,hf⟩ := root_weights hp hr
    rw [compression_pure hp.1 hr he hf]
    exact ⟨_,.join (.pure _) (.pure _),sharp_price hp hr ha hb he hf M⟩
  | join _ _ h g =>
    obtain ⟨_,ha,hb⟩ := h
    obtain ⟨_,hc,hd⟩ := g
    rw [map_add]
    exact ⟨_,ha.join hc,add_le_add hb hd⟩
  | weight hw _ h =>
    obtain ⟨_,ha,hb⟩ := h
    rw [map_smul]
    exact ⟨_,ha.weight hw,mul_le_mul_of_nonneg_left hb hw⟩

/-- Lemma 5.1. The spectator indices and dimensions are unrestricted. -/
theorem compression (hp : p ∈ Ioc (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1)
    {T : Op (Bool × A) (Bool × B)} (h : T.PosSemidef) :
    cost p (witness p r 1 • clip 1 T + witness p r (-1) • clip (-1) T) ≤ cost p T := by
  apply le_cost h
  intro a ha
  obtain ⟨b,hb,hle⟩ := compress_paid hp hr ha
  exact (cost_le hb).trans hle

theorem compress_ball (hp : p ∈ Ioc (1 : ℝ) 2) (hr : r ∈ Ioo (0 : ℝ) 1)
    {T : Op (Bool × A) (Bool × B)} (h : Ball p T) : Ball p (compress p r T) := by
  obtain ⟨_,ha⟩ := paid_exists p h.1
  obtain ⟨_,hb,_⟩ := compress_paid hp hr ha
  exact ⟨paid_psd hb,(compression hp hr h.1).trans h.2⟩

end Mregs
