module

public import HeunSpectralTrees.Spatial.Initial
public import HeunSpectralTrees.Spatial.Certificate
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-! # Convexity, monotonicity and a uniform slope bound for a single arc -/

namespace HeunSpectralTrees.Spatial

open Real Set Phase

noncomputable section

theorem turn_range {x : ℝ} (hx : x ∈ Icc 0 1) : 2*π*x ∈ Icc 0 (2*π) :=
  ⟨mul_nonneg (by positivity) hx.1, mul_le_of_le_one_right (by positivity) hx.2⟩

theorem mean_range {x : ℝ} (hx : x ∈ Icc 0 1) : 0 ≤ mean x ∧ mean x ≤ 2 :=
  arc_bounds (turn_range hx)

theorem mean_continuous : Continuous mean :=
  continuous_iff_continuousAt.mpr fun x => (meanDeriv x).continuousAt

theorem mean_full : mean 1 = 0 := by
  have hv (m : ℕ) (hm : 0 < m) : ‖wave ((m:ℝ)*(2*π))‖^2 = 0 := by
    have he := wave_sq ((m:ℝ)*(2*π))
    rw [Real.cos_nat_mul_two_pi, sub_self,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  have hz : modeEnergy (2*π) = 0 := by
    funext n
    have ha := hv (n+1) (by omega)
    have hb := hv (n+2) (by omega)
    push_cast at ha hb
    simp only [modeEnergy,ha,hb,add_zero,mul_zero,Pi.zero_apply]
  unfold mean
  rw [mul_one]
  have h := arc_sum (show 2*π ∈ Icc 0 (2*π) from ⟨by positivity,le_rfl⟩)
  rw [hz] at h
  exact h.unique hasSum_zero

theorem mean_convex : StrictConvexOn ℝ (Icc 0 1) mean := by
  apply strictConvexOn_of_deriv2_pos' (convex_Icc _ _) mean_continuous.continuousOn
  intro x hx
  have he : deriv mean = meanD := funext fun t => (meanDeriv t).deriv
  change 0 < deriv (deriv mean) x
  rw [he,(meanSecond x).deriv]
  linarith only [curvature_poly hx,(abs_le.mp (meanDD_error hx)).1]

theorem mean_anti : AntitoneOn mean (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with h|h
  · exact le_of_eq (congrArg mean h.symm)
  have hp := sub_pos.mpr (h.trans_le hy.2)
  let a := (1-y)/(1-x)
  let b := (y-x)/(1-x)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hy.2) hp.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxy) hp.le
  have he : a+b = 1 := by unfold a b; field_simp; ring
  have ht : a*x+b*1 = y := by unfold a b; field_simp; ring
  have h' := mean_convex.convexOn.2 hx (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    ha hb he
  simp only [smul_eq_mul,ht,mean_full,mul_zero,add_zero] at h'
  exact h'.trans (mul_le_of_le_one_left (mean_range hx).1 (by linarith))

theorem slope {x : ℝ} (hx : x ∈ Icc 0 1) : -(2*π^2/3) ≤ meanD x := by
  have he (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : |turnD u - 0| ≤ 2*π^2 := by
    rw [sub_zero,turnD,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 2*π^2 by positivity)]
    apply (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
    apply mul_le_of_le_one_right (by positivity)
    exact abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hc : Continuous turnD := by unfold turnD; fun_prop
  have h := integrand_error 1 hc (continuous_const (y := 0)) he hx
  simp only [pow_one,mul_zero,intervalIntegral.integral_zero,sub_zero,Nat.cast_one] at h
  unfold meanD
  linarith only [(abs_le.mp h).1]

theorem mean_shift {x s : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) (hs : s ≤ 1) :
    mean x ≤ mean s + 2*π^2/3*(s-x) := by
  let f := fun t => mean t + 2*π^2/3*t
  have hd (t : ℝ) : HasDerivAt f (meanD t + 2*π^2/3) t := by
    have hh := (meanDeriv t).add ((hasDerivAt_id' t).const_mul (2*π^2/3))
    rw [mul_one] at hh
    exact hh
  have hm : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => meanD t+2*π^2/3)
      (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).hasDerivWithinAt
    · intro t ht
      linarith only [slope (interior_subset ht)]
  have h := hm (show x ∈ Icc 0 1 from ⟨hx,hxs.trans hs⟩)
    (show s ∈ Icc 0 1 from ⟨hx.trans hxs,hs⟩) hxs
  unfold f at h
  linarith

end
end HeunSpectralTrees.Spatial
