module
public import HeunSpectralTrees.Phase.DiskPolynomial
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Angular averages and a containing disk of diameter 29/20. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase
open Real Complex

/-- The signed fraction of one turn starts at the seam. -/
def angularMean (a : ℝ) (f : ℝ → ℂ) : ℂ := ∫ t in (0:ℝ)..1, f (2*π*a*t)

/-- Average of the exponential on the directed arc with endpoint angle x. -/
def wave (x : ℝ) : ℂ := ∫ t in (0:ℝ)..1, Complex.exp (I * x * t)

theorem wave_eq (a : ℝ) :
    angularMean a (fun θ => Complex.exp (-I * θ)) = wave (-(2*π*a)) := by
  unfold angularMean wave
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Complex.ofReal_neg,Complex.ofReal_mul]
  congr 1
  ring

theorem wave_unit (x : ℝ) : ‖wave x‖ ≤ 1 := by
  unfold wave
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun t => Complex.exp (I * x * t)) (C := 1) (by
      intro t _
      rw [mul_assoc,← Complex.ofReal_mul,mul_comm I,Complex.norm_exp_ofReal_mul_I])
  simpa using h

theorem wave_one (x : ℝ) : ‖wave x - 1‖ ≤ |x| / 2 := by
  have hc : Continuous (fun t : ℝ => Complex.exp (I * x * t)) := by fun_prop
  have he : wave x - 1 =
      ∫ t in (0:ℝ)..1, Complex.exp (I * x * t) - (1:ℂ) := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable ..) intervalIntegrable_const]
    simp [wave]
  rw [he]
  calc
    _ ≤ ∫ t in (0:ℝ)..1, |x| * t := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      · refine Filter.Eventually.of_forall fun t ht => ?_
        rw [mul_assoc,← Complex.ofReal_mul]
        simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos ht.1] using
          Real.norm_exp_I_mul_ofReal_sub_one_le (x := x*t)
      · exact (continuous_const.mul continuous_id').intervalIntegrable ..
    _ = _ := by rw [intervalIntegral.integral_const_mul,integral_id]; ring

theorem wave_mul (x : ℝ) : I * x * wave x = Complex.exp (I * x) - 1 := by
  let f (t : ℝ) := Complex.exp (I * x * t)
  have hd (t : ℝ) : HasDerivAt f (I * x * f t) t := by
    simpa [f,mul_comm] using (((hasDerivAt_id' t).ofReal_comp.const_mul (I * x)).cexp)
  have hc : Continuous (fun t : ℝ => I * x * f t) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt)
  unfold wave
  rw [← intervalIntegral.integral_const_mul]
  simpa [f] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => hd t) (hc.intervalIntegrable ..)

theorem wave_improved (x : ℝ) : |x| * ‖wave x‖ ≤ 2 := by
  have h := norm_sub_le (Complex.exp (I*x)) 1
  rw [← wave_mul, norm_mul, norm_mul, norm_I, norm_real, Real.norm_eq_abs,
    one_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, norm_one] at h
  norm_num at h
  exact h

theorem wave_disk (x : ℝ) : ‖wave x - ((31/100:ℝ):ℂ)‖ ≤ 29/40 := by
  by_cases zero : x = 0
  · subst x
    have h : wave 0 = 1 := by simp [wave]
    rw [h, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hx := abs_pos.mpr zero
  by_cases small : |x| ≤ 5
  · have trig : 2*(1-Real.cos x) - 2*(31/100)*x*Real.sin x ≤
        ((29/40)^2-(31/100)^2)*x^2 := by
      have h := diskTrig hx.le small
      rcases le_total 0 x with h'|h'
      · rwa [abs_of_nonneg h'] at h
      · rw [abs_of_nonpos h',Real.cos_neg,Real.sin_neg] at h
        linarith
    have h : ‖(I * x) * (wave x - ((31/100:ℝ):ℂ))‖ ^ 2 ≤
        (|x| * (29/40))^2 := by
      rw [mul_sub,wave_mul,Complex.sq_norm,Complex.normSq_apply,mul_comm I]
      simp only [Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,Complex.one_re,Complex.one_im,Complex.mul_re,
        Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,I_re,I_im,mul_pow,sq_abs]
      linarith only [trig, Real.sin_sq_add_cos_sq x]
    rw [norm_mul,norm_mul,norm_I,norm_real,Real.norm_eq_abs,one_mul] at h
    exact (mul_le_mul_iff_right₀ hx).mp (le_of_sq_le_sq h (by positivity))
  · have h := wave_improved x
    have hn := norm_sub_le (wave x) ((31/100:ℝ):ℂ)
    rw [norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 31/100)] at hn
    nlinarith [norm_nonneg (wave x)]

end HeunSpectralTrees.Phase
