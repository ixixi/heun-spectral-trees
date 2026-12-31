module
public import HeunSpectralTrees.Phase.Means
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The phase and the derivative of the normalized exponential integral -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase
open Real Complex Filter Set MeasureTheory Topology

theorem wave_sinc (t : ℝ) : wave (2*t) = Complex.exp (I*t) * Real.sinc t := by
  by_cases ht : t = 0
  · simp [ht,wave]
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have htrig : 2 * (Real.sin t : ℂ) * I = Complex.exp (I*t) - Complex.exp (-(I*t)) := by
    rw [Complex.ofReal_sin,Complex.two_sin,mul_assoc,I_mul_I,neg_mul,mul_comm I, mul_neg_one]
    ring
  apply mul_left_cancel₀ (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero ht)))
  rw [wave_mul,Real.sinc_of_ne_zero ht,Complex.ofReal_div]
  calc
    _ = Complex.exp (I*t) * (Complex.exp (I*t) - Complex.exp (-(I*t))) := by
      rw [mul_sub,← Complex.exp_add,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
      push_cast
      ring_nf
    _ = _ := by
      rw [← htrig]
      push_cast
      field_simp

theorem wave_conj (t : ℝ) : star (wave t) = wave (-t) := by
  have he := wave_sinc (t/2)
  have he' := wave_sinc (-(t/2))
  rw [mul_div_cancel₀ _ two_ne_zero] at he
  rw [mul_neg,mul_div_cancel₀ _ two_ne_zero] at he'
  rw [he,he',star_mul',Complex.star_def,← Complex.exp_conj]
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,Real.sinc_neg,ofReal_neg,mul_neg,neg_mul]

theorem wave_deriv (t : ℝ) :
    ∃ d : ℂ, HasDerivAt (fun x : ℝ => wave (2*x)) d t ∧ ‖d‖ ≤ 1 := by
  let F (x w : ℝ) := Complex.exp (I * ((2*x:ℝ):ℂ) * w)
  let D (x w : ℝ) := F x w * (I * 2 * w)
  have hc (x) : Continuous (F x) := by unfold F; fun_prop
  have hD (x) : Continuous (D x) := by unfold D F; fun_prop
  have hn (x w : ℝ) (hw : 0 ≤ w) : ‖D x w‖ = 2*w := by
    unfold D F
    rw [norm_mul,mul_assoc I,← Complex.ofReal_mul,mul_comm I,Complex.norm_exp_ofReal_mul_I,
      one_mul,norm_mul,norm_mul,norm_I,one_mul,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hw]
  have hd (x w : ℝ) : HasDerivAt (fun y => F y w) (D x w) x := by
    simpa [F,D] using ((((hasDerivAt_id' x).const_mul 2).ofReal_comp.const_mul I).mul_const
      (w:ℂ)).cexp
  have hb : IntervalIntegrable (fun w : ℝ => 2*w) volume 0 1 :=
    (continuous_const.mul continuous_id').intervalIntegrable ..
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (x₀ := t) (s := Set.univ) univ_mem
    (Eventually.of_forall fun x => (hc x).aestronglyMeasurable)
    ((hc t).intervalIntegrable 0 1) (hD t).aestronglyMeasurable
    (Eventually.of_forall fun w hw x _ => (hn x w ((uIoc_of_le (show (0:ℝ) ≤ 1 from zero_le_one) ▸ hw :
      w ∈ Ioc (0:ℝ) 1).1.le)).le) hb
    (Eventually.of_forall fun w _ x _ => hd x w)
  refine ⟨_,h.2,?_⟩
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun w hw => (hn t w hw.1.le).le) hb).trans ?_
  rw [intervalIntegral.integral_const_mul,integral_id]
  norm_num

end HeunSpectralTrees.Phase
