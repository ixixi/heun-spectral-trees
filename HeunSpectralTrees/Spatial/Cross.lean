module

public import HeunSpectralTrees.Spatial.Endpoints

@[expose] public section

/-! # The real part of the scalar product of two wave averages -/

namespace HeunSpectralTrees.Spatial

open Phase Real Set MeasureTheory

noncomputable section

theorem wave_phasor (x : ℝ) : wave x = ∫ t in (0:ℝ)..1, phasor (x*t) := by
  unfold wave phasor
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [Complex.ofReal_mul]
  congr 1
  ring

theorem wave_re (x : ℝ) : (wave x).re = ∫ t in (0:ℝ)..1, cos (x*t) := by
  have hc : Continuous (fun t : ℝ => phasor (x*t)) := by unfold phasor; fun_prop
  rw [wave_phasor,← Complex.reCLM_apply,← Complex.reCLM.intervalIntegral_comp_comm
    (hc.intervalIntegrable ..)]
  simp only [Complex.reCLM_apply,phasor_re]

theorem wave_im (x : ℝ) : (wave x).im = ∫ t in (0:ℝ)..1, sin (x*t) := by
  have hc : Continuous (fun t : ℝ => phasor (x*t)) := by unfold phasor; fun_prop
  rw [wave_phasor,← Complex.imCLM_apply,← Complex.imCLM.intervalIntegral_comp_comm
    (hc.intervalIntegrable ..)]
  simp only [Complex.imCLM_apply,phasor_im]

theorem wave_re_neg (x : ℝ) : (wave (-x)).re = (wave x).re := by
  simp only [wave_re,neg_mul,cos_neg]

theorem wave_im_neg (x : ℝ) : (wave (-x)).im = -(wave x).im := by
  simp only [wave_im,neg_mul,sin_neg,intervalIntegral.integral_neg]

theorem double_cos (x y : ℝ) :
    (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, cos (x*t+y*u)) =
    (wave x * wave y).re := by
  have he (t : ℝ) : (∫ u in (0:ℝ)..1, cos (x*t+y*u)) =
      cos (x*t)*(wave y).re - sin (x*t)*(wave y).im := by
    simp only [Real.cos_add]
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,wave_re,wave_im]
    all_goals apply Continuous.intervalIntegrable; fun_prop
  simp only [he]
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,← wave_re,← wave_im,Complex.mul_re]
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem response_sq_unit (x y n : ℝ) :
    ‖response x y 1 1 n‖^2 = ‖wave (n*(2*π*x))‖^2 + ‖wave (n*(2*π*y))‖^2 -
      2*(wave (n*(2*π*x))*wave (n*(2*π*y))).re := by
  simp only [response,Complex.ofReal_one,one_mul,neg_mul,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,wave_re_neg,wave_im_neg]
  ring

def cross (x y : ℝ) (n : ℕ) :=
  ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, modePair n (x*t+y*u)

theorem cross_eq (x y : ℝ) (n : ℕ) :
    cross x y n = coeff n *
      ((wave (((n:ℝ)+1)*x)*wave (((n:ℝ)+1)*y)).re +
        (wave (((n:ℝ)+2)*x)*wave (((n:ℝ)+2)*y)).re) := by
  let f (m t u : ℝ) := cos (m*x*t+m*y*u)
  have hc (m : ℝ) : Continuous (fun t => ∫ u in (0:ℝ)..1, f m t u) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by unfold Function.uncurry f; fun_prop) _ _
  have he (t : ℝ) : (∫ u in (0:ℝ)..1, modePair n (x*t+y*u)) =
       coeff n * ((∫ u in (0:ℝ)..1, f ((n:ℝ)+1) t u) +
                   ∫ u in (0:ℝ)..1, f ((n:ℝ)+2) t u) := by
    simp only [modePair,f,mul_add,← mul_assoc]
    rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    all_goals apply Continuous.intervalIntegrable; fun_prop
  simp only [cross,he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((hc _).intervalIntegrable ..) ((hc _).intervalIntegrable ..)]
  unfold f
  rw [double_cos,double_cos]

theorem mode_cross (x y : ℝ) (n : ℕ) :
    mode x y 1 1 n = modeEnergy (2*π*x) n + modeEnergy (2*π*y) n -
      2*cross (2*π*x) (2*π*y) n := by
  simp only [mode,modeEnergy,response_sq_unit,cross_eq,neg_mul,wave_neg_sq,
    Complex.mul_re,wave_re_neg,wave_im_neg]
  ring

end
end HeunSpectralTrees.Spatial
