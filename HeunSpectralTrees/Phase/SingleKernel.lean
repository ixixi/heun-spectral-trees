module
public import HeunSpectralTrees.Phase.Moments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The even and odd components of the linear average on one arc. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase
open Real Complex intervalIntegral
open scoped ComplexConjugate

theorem equal_norms (a : ℝ) : ‖B₀ a‖ = ‖B₁ a‖ := by
  have h : B₁ a = kernel a 1 * conj (B₀ a) := by
    have e := integral_comp_sub_left (fun t : ℝ => (t:ℂ)*kernel a t)
      (a := (0:ℝ)) (b := 1) 1
    rw [sub_self,sub_zero] at e
    have g : conj (B₀ a) = ∫ t in (0:ℝ)..1, (1-(t:ℂ))*kernel (-a) t := by
      unfold B₀
      rw [integral_of_le zero_le_one,integral_of_le zero_le_one,← integral_conj]
      simp only [map_mul,map_sub,map_one,conj_ofReal,kernel_neg]
    rw [B₁,← e,g,← integral_const_mul]
    apply integral_congr
    intro t _
    dsimp only
    rw [Complex.ofReal_sub,Complex.ofReal_one,mul_left_comm]
    congr 1
    unfold kernel
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h,norm_mul,kernel_norm,one_mul,norm_conj]

theorem components (a x y : ℝ) :
    ‖response a x y‖^2 = ((x+y)/2)^2 * ‖B₀ a+B₁ a‖^2 +
      ((x-y)/2)^2 * ‖B₀ a-B₁ a‖^2 := by
  have he := congrArg (fun t : ℝ => t^2) (equal_norms a)
  unfold response
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im] at he ⊢
  linarith only [congrArg (fun t : ℝ => (x^2-y^2)*t) he]

theorem even_norm {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ‖B₀ a+B₁ a‖ = Real.sin (π*a)/(π*a) := by
  have e : B₀ a + B₁ a = wave (-(2*π*a)) := by
    rw [← moment_zero,← wave_eq]
    simp [moment,angularMean,kernel]
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos pi_pos ha).le
    (mul_le_of_le_one_right pi_pos.le ha')
  let t := -(2*π*a)
  have h : (2*(π*a)*‖wave t‖)^2 = (2*Real.sin (π*a))^2 := by
    have he : 2*(π*a)*‖wave t‖ = ‖I*t*wave t‖ := by
      rw [norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs]
      unfold t
      rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*π*a),mul_assoc 2 π a]
    rw [he,wave_mul,Complex.sq_norm,Complex.normSq_apply,mul_comm I]
    simp only [Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im,Complex.one_re,Complex.one_im]
    have hh := Real.sin_sq_add_cos_sq t
    have hd : Real.cos t = 1-2*Real.sin (π*a)^2 := by
      unfold t
      rw [Real.cos_neg,mul_assoc,Real.cos_two_mul']
      linarith only [Real.sin_sq_add_cos_sq (π*a)]
    linarith only [hh,hd]
  rw [e,eq_div_iff (mul_pos pi_pos ha).ne']
  change ‖wave t‖*(π*a) = _
  linarith only [le_of_sq_le_sq h.le (by positivity), le_of_sq_le_sq h.ge (by positivity)]

theorem odd_eq (a : ℝ) (c : ℂ) :
    B₀ a - B₁ a =
      ∫ t in (0:ℝ)..1, ((1-2*t:ℝ):ℂ)*(kernel a t-c) := by
  have h := kernel_cont a
  have hz : (∫ t in (0:ℝ)..1, ((1-2*t:ℝ):ℂ)*c) = 0 := by
    rw [integral_mul_const,integral_of_le zero_le_one,integral_complex_ofReal,
      ← integral_of_le zero_le_one,integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) ..),
      integral_const,integral_const_mul,integral_id]
    norm_num
  simp_rw [mul_sub]
  rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..),hz,sub_zero]
  unfold B₀ B₁
  rw [← integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..)]
  apply integral_congr
  intro t _
  dsimp only
  push_cast
  ring

end HeunSpectralTrees.Phase
