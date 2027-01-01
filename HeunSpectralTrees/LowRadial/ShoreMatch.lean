module

public import HeunSpectralTrees.LowRadial.ShoreTurn
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

/-! # The seam relations and the radial integral up to the tip -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.Finite.Low MeasureTheory
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)} {x : ℝ}

theorem parameter_pos (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (x : ℝ) :
    0 < tipParameter Q i x := Real.exp_pos _

theorem parameter_lt (h : x < (Q i).re) : tipParameter Q i x < 1 :=
  Real.exp_lt_one_iff.mpr (sub_neg.mpr h)

theorem before_tip (hk : 1 < k) (hQ : Good Q) (h : x < (Q i).re) :
    g Q i x = (phase k 2)⁻¹ * f Q i x := by
  let t := tipParameter Q i x
  have he : side Q i i t = ↑(1-t) := by simp [side]
  have ht : 0 < 1-t := sub_pos.mpr (parameter_lt h)
  rw [g_eq,f_eq hk,sheet_positive hQ he ht,root_positive ht]
  ring

theorem after_tip (hk : 1 < k) (h : (Q i).re < x) :
    g Q i x = f Q i x := by
  let t := tipParameter Q i x
  have he : side Q i i t = ↑(1-t) := by simp [side]
  have ht : 1-t < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr (sub_pos.mpr h))
  have ha : tilt Q i i = -(Real.pi/2) := by simp [tilt,neg_div]
  have hp : (phase k 2)⁻¹*phase k 1 = phase k (-1) := by
    rw [← phase_rev,← phase_add]; rfl
  rw [g_eq,f_eq hk,sheet_upper he ht ha,root_negative ht,← hp]
  ring

theorem lead_parameter (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (x : ℝ) :
    logLead Q i x = radialFactor Q i * ↑(tipParameter Q i x ^ ((k:ℝ)⁻¹)) := by
  rw [logLead,radialFactor,Real.rpow_def_of_pos (parameter_pos _ _ _),tipParameter,
    Real.log_exp,ofReal_exp,mul_assoc,← exp_add]
  congr 2
  have he : (x:ℂ)+(lo Q i:ℂ)*I = Q i + ↑(x-(Q i).re) := by
    apply Complex.ext <;> simp [lo]
  rw [he,add_div]
  push_cast
  simp [div_eq_mul_inv]

theorem f_parameter (hk : 1 < k) (h : x < (Q i).re) :
    f Q i x = tipParameter Q i x • (radialFactor Q i * kernel i Q (tipParameter Q i x)) := by
  have h0 := parameter_pos Q i x
  have h1 := parameter_lt h
  rw [f_eq hk,root_positive (sub_pos.mpr h1),abs_of_pos (sub_pos.mpr h1),
    lead_parameter,kernel_sheet,real_density ⟨h0.le,h1.le⟩,Real.rpow_sub_one h0.ne',
    Complex.real_smul,ofReal_mul,ofReal_div]
  have hne : (tipParameter Q i x:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  field_simp

theorem tip_image (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    tipParameter Q i '' Iio (Q i).re = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨parameter_pos _ _ _,parameter_lt hx⟩
  · rintro ⟨h,h'⟩
    exact ⟨Real.log t+(Q i).re,add_lt_of_neg_left _ (Real.log_neg h h'),
      by rw [tipParameter,add_sub_cancel_right,Real.exp_log h]⟩

theorem integral_to_tip (hk : 1 < k) (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    (∫ x in Iic (Q i).re, f Q i x) = periods Q i := by
  have hd (x : ℝ) : HasDerivAt (tipParameter Q i) (tipParameter Q i x) x := by
    unfold tipParameter
    simpa using ((hasDerivAt_id' x).sub_const (Q i).re).exp
  have hin : Function.Injective (tipParameter Q i) :=
    fun _ _ h => sub_left_inj.mp (Real.exp_injective h)
  rw [integral_Iic_eq_integral_Iio,periods,← integral_const_mul,← tip_image Q i,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Iio
      (fun x _ => (hd x).hasDerivWithinAt) hin.injOn]
  apply setIntegral_congr_fun measurableSet_Iio
  intro x hx
  dsimp only
  rw [f_parameter hk (show x < (Q i).re from hx),abs_of_pos (parameter_pos _ _ _)]

end
end HeunSpectralTrees.LowRadial
