module

public import HeunSpectralTrees.Spatial.Cross

@[expose] public section

/-! # The two-variable pairing on the closed triangle of angular widths -/

namespace HeunSpectralTrees.Spatial

open Real Set MeasureTheory Phase

noncomputable section

theorem modePair_le (n : ℕ) (x : ℝ) : ‖modePair n x‖ ≤ 2*coeff n := by
  rw [modePair,Real.norm_eq_abs,abs_mul,abs_of_nonneg (coeff_pos n).le,
    mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (coeff_pos n).le
  apply (abs_add_le _ _).trans
  linarith only [Real.abs_cos_le_one (((n:ℝ)+1)*x),Real.abs_cos_le_one (((n:ℝ)+2)*x)]

theorem cross_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 2*π) :
    HasSum (cross x y) (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, 2-kernel (x*t+y*u)) := by
  have hb (n : ℕ) (t : ℝ) := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (f := fun u => modePair n (x*t+y*u)) (C := 2*coeff n)
    (fun u _ => modePair_le _ _)
  have hc (n : ℕ) : Continuous (fun t => ∫ u in (0:ℝ)..1, modePair n (x*t+y*u)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by unfold Function.uncurry modePair; fun_prop) _ _
  have hu (n : ℕ) (t : ℝ) : Continuous (fun u => modePair n (x*t+y*u)) := by
    unfold modePair
    fun_prop
  unfold cross
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => 2*coeff n) (fun n => (hc n).aestronglyMeasurable)
    (fun n => ae_of_all _ fun t _ => by simpa using hb n t)
    (ae_of_all _ fun _ _ => coeff_sum.summable.mul_left 2)
    intervalIntegrable_const (ae_of_all _ fun t ht => ?_)
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => 2*coeff n) (fun n => (hu n t).aestronglyMeasurable)
    (fun n => ae_of_all _ fun _ _ => modePair_le _ _)
    (ae_of_all _ fun _ _ => coeff_sum.summable.mul_left 2)
    intervalIntegrable_const (ae_of_all _ fun u hu => ?_)
  rw [uIoc_of_le zero_le_one] at ht hu
  exact kernel_sum ⟨add_nonneg (mul_nonneg hx ht.1.le) (mul_nonneg hy hu.1.le),
    (add_le_add (mul_le_of_le_one_right hx ht.2) (mul_le_of_le_one_right hy hu.2)).trans hs⟩

def diffEnergy (x y : ℝ) := ∑' n, mode x y 1 1 n

theorem diff_symm (x y : ℝ) : diffEnergy x y = diffEnergy y x := by
  apply tsum_congr
  intro n
  rw [mode_cross,mode_cross,add_comm (modeEnergy _ n),cross_eq,cross_eq,
    mul_comm (wave _),mul_comm (wave (((n:ℝ)+2)*(2*π*x)))]

theorem diff_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1) :
    diffEnergy x y ≤ pairBound := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [diff_symm]
    simpa only [diffEnergy,across,sub_zero,mul_one,mul_zero] using
      zero_width_bound (show y ∈ Icc 0 1 from ⟨hy,by linarith⟩)
  rcases hy.eq_or_lt with g|g
  · subst y
    simpa only [diffEnergy,across,sub_zero,mul_one,mul_zero] using
      zero_width_bound (show x ∈ Icc 0 1 from ⟨hx,by linarith⟩)
  unfold diffEnergy
  rw [(mode_sum 1 1 h g hs).tsum_eq]
  simpa only [magnitude,pair,sub_self,zero_mul,one_mul,zero_add] using distance_bound h g hs

theorem kernel_integral (x y : ℝ) :
    (∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, 2-kernel (x*t+y*u)) =
      2 - ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, kernel (x*t+y*u) := by
  have hc : Continuous (fun t => ∫ u in (0:ℝ)..1, kernel (x*t+y*u)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by unfold Function.uncurry kernel; fun_prop) _ _
  have he (t : ℝ) : (∫ u in (0:ℝ)..1, 2-kernel (x*t+y*u)) =
      2 - ∫ u in (0:ℝ)..1, kernel (x*t+y*u) := by
    have hu : Continuous (fun u => kernel (x*t+y*u)) := by unfold kernel; fun_prop
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hu.intervalIntegrable ..)]
    simp
  simp only [he]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable ..)]
  simp

theorem double_integral {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1) :
    diffEnergy x y = mean x + mean y - 4 +
      2*(∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, kernel (2*π*x*t + 2*π*y*u)) := by
  have h₁ := arc_sum (turn_range (x := x) ⟨hx,by linarith⟩)
  have h₂ := arc_sum (turn_range (x := y) ⟨hy,by linarith⟩)
  have h₃ := cross_sum (x := 2*π*x) (y := 2*π*y) (by positivity) (by positivity)
    (by rw [← mul_add]; exact mul_le_of_le_one_right (by positivity) hs)
  have h := (h₁.add h₂).sub (h₃.mul_left 2)
  have hu : HasSum (mode x y 1 1) _ := h.congr_fun (fun n => mode_cross x y n)
  unfold diffEnergy mean
  rw [hu.tsum_eq,kernel_integral]
  ring

end
end HeunSpectralTrees.Spatial
