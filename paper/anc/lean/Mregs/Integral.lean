import Mregs.Profile

/-! The integral representation used on p. 11. -/
noncomputable section
open Real Set
namespace Mregs

variable {d p v : ℝ}

theorem gain_integral (d : ℝ) (hp : 1 < p) (hv : v ∈ Ico (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..v, (d - record p s) / (1 - s^2)) = gain d p v := by
  have hc : ContinuousOn (record p) (Icc 0 v) := by
    exact ((continuousOn_id' _).add ((continuousOn_id' _).rpow_const (fun _ _ => .inr
      (sub_nonneg.mpr hp.le)))).div
      (continuousOn_const.add ((continuousOn_id' _).rpow_const (fun _ _ => .inr (by linarith))))
      (fun x hx => by have := hx.1; dsimp; positivity)
  have hi : ContinuousOn (fun s => (d - record p s) / (1 - s^2)) (Icc 0 v) := by
    apply (continuousOn_const.sub hc).div (continuousOn_const.sub ((continuousOn_id' _).pow 2))
    intro x hx
    have := hx.2.trans_lt hv.2
    exact ne_of_gt (show 0 < 1 - x^2 by nlinarith [hx.1])
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := gain d p) hv.1
    (fun s hs => (gain_deriv d hp hs.1 (hs.2.trans_lt hv.2)).continuousAt.continuousWithinAt)
    (fun s hs => gain_deriv d hp hs.1.le (hs.2.trans hv.2)) (hi.intervalIntegrable_of_Icc hv.1)
  rwa [gain_zero d hp, sub_zero] at ht

theorem integral_maximum (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    IsGreatest ((fun v => ∫ s in (0 : ℝ)..v, (d - record p s) / (1 - s^2)) '' Ico 0 1)
      (log 2 / 2 * (1 - curve d p)) := by
  rw [curve, ← gain_profile]
  have hr := (radius_spec hd hp).1
  refine ⟨⟨radius d p,⟨hr.1.le,hr.2⟩,gain_integral d hp ⟨hr.1.le,hr.2⟩⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (gain_integral d hp hv).trans_le (gain_max hd hp hv)

theorem cutoff_integral (hd : d ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) :
    (∫ s in (0 : ℝ)..cutoff d p, d - s ^ (p-1)) = area d p := by
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive d p)
    (f' := fun s => d - s ^ (p-1)) (a := 0) (b := cutoff d p)
    (fun s _ => primitive_deriv d hp s)
    ((continuousOn_const.sub ((continuousOn_id' _).rpow_const fun _ _ =>
      .inr (sub_nonneg.mpr hp.le))).intervalIntegrable)
  rwa [primitive_zero d hp,sub_zero,primitive_cutoff hd hp] at ht

end Mregs
