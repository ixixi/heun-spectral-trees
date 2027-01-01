module

public import HeunSpectralTrees.Finite.HighModes
public import HeunSpectralTrees.Spatial.CircleParseval
public import HeunSpectralTrees.Velocity.Bounds

@[expose] public section

/-! # The velocity variance as a sum over nonconstant modes -/

namespace HeunSpectralTrees.Finite.High.Modes

open Real Spatial.Circle Phase MeasureTheory

noncomputable section

def spectrum (v : ℝ → ℝ) := coeff (fun y => (v y : ℂ))

theorem spectrum_zero (v : ℝ → ℝ) : spectrum v 0 = (velocityMean v:ℂ) := by
  simp [spectrum,coeff,velocityMean,intervalIntegral.integral_ofReal]

theorem spectrum_neg (v : ℝ → ℝ) (n : ℤ) : ‖spectrum v (-n)‖ = ‖spectrum v n‖ := by
  unfold spectrum
  rw [coeff_real]
  simp

theorem variance (v : ℝ → ℝ) (hv : Continuous v) :
    HasSum (variation (spectrum v))
      (∫ w in (0:ℝ)..1, (v (2*π*w)-velocityMean v)^2) := by
  let f : ℝ → ℝ := fun w => v (2*π*w)
  have hc : Continuous f := by unfold f; fun_prop
  have hp := parseval_sq (continuous_regular (f := fun y => (v y : ℂ)) (by fun_prop))
  have e : (∫ w in (0:ℝ)..1, (v (2*π*w)-velocityMean v)^2) =
      (∫ w in (0:ℝ)..1, ‖(v (2*π*w):ℂ)‖^2)-‖spectrum v 0‖^2 := by
    let m := velocityMean v
    have ht : (fun w => (f w-m)^2) = fun w => f w^2-2*m*f w+m^2 := by
      funext w
      ring
    change (∫ w in (0:ℝ)..1, (f w-m)^2) = (∫ w in (0:ℝ)..1, ‖(f w:ℂ)‖^2)-_
    rw [ht, intervalIntegral.integral_add
      ((show Continuous (fun w => f w^2-2*m*f w) by fun_prop).intervalIntegrable ..)
      intervalIntegrable_const,intervalIntegral.integral_sub
      ((show Continuous (fun w => f w^2) by fun_prop).intervalIntegrable ..) ((hc.const_mul _).intervalIntegrable ..),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,spectrum_zero]
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,smul_eq_mul]
    change (∫ w in (0:ℝ)..1, f w^2)-2*m*m+(1-0)*m^2 = (∫ w in (0:ℝ)..1, f w^2)-m^2
    ring
  rw [e]
  refine (hp.sub (hasSum_ite_eq (0:ℤ) (‖spectrum v 0‖^2))).congr_fun fun n => ?_
  by_cases hn : n = 0 <;> simp [hn,spectrum,variation]

end
end HeunSpectralTrees.Finite.High.Modes
