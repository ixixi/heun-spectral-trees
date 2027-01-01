module

public import HeunSpectralTrees.Spatial.Waves
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # Integrating the point pairing and summing the squared wave averages -/

namespace HeunSpectralTrees.Spatial

open HeunSpectralTrees.Phase Real Set MeasureTheory

noncomputable section

def arcEnergy (x : ℝ) := ∫ t in (0:ℝ)..1, 2*(1-t)*(2-kernel (x*t))

def modeEnergy (x : ℝ) (n : ℕ) := coeff n *
  (‖wave (((n:ℝ)+1)*x)‖^2 + ‖wave (((n:ℝ)+2)*x)‖^2)

theorem mode_integral (x : ℝ) (n : ℕ) :
    (∫ t in (0:ℝ)..1, 2*(1-t)*modePair n (x*t)) = modeEnergy x n := by
  have he (t : ℝ) : 2*(1-t)*modePair n (x*t) =
      coeff n * (2*(1-t)*Real.cos (((n:ℝ)+1)*x*t) + 2*(1-t)*Real.cos (((n:ℝ)+2)*x*t)) := by
    unfold modePair
    rw [← mul_assoc ((n:ℝ)+1),← mul_assoc ((n:ℝ)+2)]
    ring
  have hc (u : ℝ) : Continuous (fun t => 2*(1-t)*Real.cos (u*t)) := by fun_prop
  simp only [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((hc _).intervalIntegrable ..) ((hc _).intervalIntegrable ..),
    ← wave_integral,← wave_integral]
  rfl

theorem mode_dom (n : ℕ) (x : ℝ) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖2*(1-t)*modePair n (x*t)‖ ≤ 4*coeff n := by
  have h := (coeff_pos n).le
  have h' := sub_nonneg.mpr ht.2
  unfold modePair
  rw [Real.norm_eq_abs, abs_mul, abs_mul (coeff n), abs_of_nonneg h,
    abs_of_nonneg (mul_nonneg (by norm_num) h')]
  have hu : |Real.cos (((n:ℝ)+1)*(x*t))+Real.cos (((n:ℝ)+2)*(x*t))| ≤ 2 := by
    apply (abs_add_le _ _).trans
    linarith [Real.abs_cos_le_one (((n:ℝ)+1)*(x*t)), Real.abs_cos_le_one (((n:ℝ)+2)*(x*t))]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu h) (by positivity)).trans
    (by nlinarith [mul_nonneg h ht.1.le])

theorem arc_sum {x : ℝ} (hx : x ∈ Icc 0 (2*π)) :
    HasSum (modeEnergy x) (arcEnergy x) := by
  have hc (n : ℕ) : Continuous (fun t => 2*(1-t)*modePair n (x*t)) := by
    unfold modePair
    fun_prop
  have h : HasSum (fun n => ∫ t in (0:ℝ)..1, 2*(1-t)*modePair n (x*t)) (arcEnergy x) := by
    unfold arcEnergy
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => 4*coeff n) (fun n => (hc n).aestronglyMeasurable) ?_
      (ae_of_all _ fun _ _ => coeff_sum.summable.mul_left 4) intervalIntegrable_const ?_
    · intro n
      refine ae_of_all _ fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact mode_dom n x ht
    · refine ae_of_all _ fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have hxt : x*t ∈ Icc 0 (2*π) := ⟨mul_nonneg hx.1 ht.1.le,
        (mul_le_of_le_one_right hx.1 ht.2).trans hx.2⟩
      exact (kernel_sum hxt).mul_left _
  simpa only [mode_integral] using h

theorem arc_bounds {x : ℝ} (hx : x ∈ Icc 0 (2*π)) :
    0 ≤ arcEnergy x ∧ arcEnergy x ≤ 2 := by
  have h := arc_sum hx
  constructor
  · exact ge_of_tendsto h (Filter.Eventually.of_forall fun s =>
      Finset.sum_nonneg fun n _ => mul_nonneg (coeff_pos n).le (add_nonneg
        (sq_nonneg _) (sq_nonneg _)))
  · have hm (u : ℝ) : ‖wave u‖^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (wave_unit u) 2
    have hu (n : ℕ) : modeEnergy x n ≤ coeff n + coeff n := by
      unfold modeEnergy
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left (by linarith [hm (((n:ℝ)+1)*x),hm (((n:ℝ)+2)*x)])
        (coeff_pos n).le
    simpa only [one_add_one_eq_two] using hasSum_le hu h (coeff_sum.add coeff_sum)

end
end HeunSpectralTrees.Spatial
