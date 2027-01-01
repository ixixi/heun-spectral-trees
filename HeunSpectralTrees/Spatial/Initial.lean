module

public import HeunSpectralTrees.Spatial.Errors
public import HeunSpectralTrees.Spatial.Cutoffs

@[expose] public section

/-! # The upper bound for the shortest reference turn -/

namespace HeunSpectralTrees.Spatial

open Real Set

noncomputable section

def smallK (s : ℝ) := π*s - s^2/2 - π*s^3/6

theorem smallK_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ π) : smallK s ≤ kernel s := by
  have hc := Phase.cos4 hs
  have h := (abs_le.mp (Real.abs_sub_sin_le s)).2
  rw [abs_of_nonneg hs] at h
  have ht := mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ sin s-s+s^3/6 by linarith)
  unfold smallK kernel
  linarith only [ht,hc,sq_nonneg (s^2)]

theorem weight_smallK (x : ℝ) :
    (∫ t in (0:ℝ)..1, 2*(1-t)*(2-smallK (x*t))) =
    2 - π*x/3 + x^2/12 + π*x^3/60 := by
  have he (t : ℝ) : 2*(1-t)*(2-smallK (x*t)) =
      2*(1-t)*t^0*2 + 2*(1-t)*t^1*(-π*x) + 2*(1-t)*t^2*(x^2/2) +
        2*(1-t)*t^3*(π*x^3/6) := by unfold smallK; ring
  have hc (n : ℕ) (a : ℝ) :
      IntervalIntegrable (fun t => 2*(1-t)*t^n*a) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  simp only [he]
  rw [intervalIntegral.integral_add (((hc _ _).add (hc _ _)).add (hc _ _)) (hc _ _),
    intervalIntegral.integral_add ((hc _ _).add (hc _ _)) (hc _ _),
    intervalIntegral.integral_add (hc _ _) (hc _ _),weight_int,weight_int,weight_int,weight_int]
  norm_num
  ring

theorem arc_small {x : ℝ} (hx : x ∈ Icc 0 π) :
    arcEnergy x ≤ 2 - π*x/3 + x^2/12 + π*x^3/60 := by
  rw [← weight_smallK]
  unfold arcEnergy
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable
    unfold kernel
    fun_prop
  · apply Continuous.intervalIntegrable
    unfold smallK
    fun_prop
  · intro t ht
    have h := smallK_le (mul_nonneg hx.1 ht.1)
      ((mul_le_of_le_one_right hx.1 ht.2).trans hx.2)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h _)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2))

theorem initial_angular {k : ℕ} (hk : 5 ≤ k) :
    mean (1/((k:ℝ)+1)) ≤ angularUpper k := by
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have hn : 0 < (k:ℝ)+1 := by positivity
  have h₁ : 2*π*(1/((k:ℝ)+1)) ≤ π := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hn]
    nlinarith [Real.pi_pos]
  refine (arc_small ⟨by positivity,h₁⟩).trans ?_
  have h₂ : 986/100 ≤ π^2 := by nlinarith [Real.pi_gt_d4]
  have h₃ : π^2 ≤ 10 := by nlinarith [Real.pi_lt_d4,Real.pi_pos]
  have h₄ : π^4 ≤ 100 := by nlinarith [sq_nonneg (10-π^2),sq_nonneg π]
  unfold angularUpper
  dsimp only
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg ((k:ℝ)+1)),
    mul_le_mul_of_nonneg_right h₃ hn.le,h₄]

end
end HeunSpectralTrees.Spatial
