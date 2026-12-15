import Mregs.Moves

/-! GHZ normalization by separable feasibility and the increment bounds. -/
noncomputable section
open Matrix Real Set
open scoped Matrix ComplexOrder MatrixOrder
namespace Mregs

def halfRoot : ℂ := ↑(√((1:ℝ)/(1+1)))

theorem halfRoot_sq : halfRoot * halfRoot = (1:ℂ)/(1+1) := by
  rw [halfRoot,← Complex.ofReal_mul,← sq,Real.sq_sqrt (by positivity)]
  push_cast
  rfl

theorem halfRoot_real : (starRingEnd ℂ) halfRoot = halfRoot := Complex.conj_ofReal _

def ghzVec : Triple Bool Bool Bool :=
  .of fun i j => if i = (j,j) then halfRoot else 0

def ghzMix : Op Bool Bool :=
  ∑ i : Bool, ((1:ℝ)/(1+1)) • ket (vecMulVec (key i) (star (key i)))

def ghzSpec : Spectrum Bool Bool where
  U := 1
  r i := if i.1 = i.2 then 1/(1+1) else 0
  nn i := by split <;> positivity

theorem ghz_reduced : reduced ghzVec = ghzMix := by
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [reduced,ghzVec,mul_apply,conjTranspose_apply,ghzMix,ket,vec,key,
      vecMulVec_apply,Pi.single_apply,Complex.real_smul,halfRoot_real,halfRoot_sq]

theorem ghz_density : ghzMix = density ghzSpec := by
  rw [density,spect_eq]
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [ghzSpec,ghzMix,ket,vec,key,vecMulVec_apply,Pi.single_apply,
      Complex.real_smul,diagonal_apply]

theorem ghz_unit : unitVec ghzVec := by
  rw [unitVec,ghz_reduced,ghz_density,density,spect_trace]
  norm_num [ghzSpec,Fintype.sum_prod_type]

def ghz := wire ghzVec ghz_unit

theorem ghz_entropy : entropy (expect (reduced ghzVec)) = 1 := by
  have hs := pure_state ghz_unit
  rw [ghz_reduced,ghz_density] at hs ⊢
  rw [entropy_formula hs,shannon]
  have he : bits (1/(1+1)) = -1 := by
    rw [bits,one_div,Real.log_inv,show (1:ℝ)+1=2 by norm_num,neg_div,
      div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  simp only [ghzSpec,Fintype.sum_prod_type,Fintype.sum_bool,ite_true,Bool.true_eq_false,
    Bool.false_eq_true,ite_false,he]
  norm_num

theorem ghz_measure (p : Parameter) : measureE p ghz = 1 := by
  have hp := closed_parameter p
  have hh : Ball p.val (reduced ghzVec) := by
    rw [ghz_reduced,ghzMix]
    exact separable_price hp.1.le (fun i => by simp [key,corr,dotProduct_single])
      (fun i => by simp [key,corr,dotProduct_single]) (fun _ => by positivity) (by norm_num)
  change mean (difference (resourceCost p) ghz) = _
  apply mean_constant
  intro y
  induction y using Quotient.inductionOn with
  | _ y =>
    change pureCost p.val (productVec ghzVec y.ψ) - pureCost p.val y.ψ = 1
    rw [pureCost,pureCost,reduced_product]
    have hr := pure_state ghz_unit
    have he := increment_bounds hp hr (pure_state y.unit)
    rw [feasible_value hp hr hh,ghz_entropy] at he
    exact le_antisymm he.2 he.1

end Mregs
