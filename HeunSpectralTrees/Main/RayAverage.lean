module

public import HeunSpectralTrees.Main.RayDisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing averages with the value at the disk centre -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Set Filter Topology Metric

variable {φ : ℂ → ℂ} {x t : ℂ} {r B : ℝ}

theorem DiskTest.moment_error (h : DiskTest φ t r B) (x : ℂ) :
    ‖(t-x) * poleMoment φ x - ∫ z, φ z‖ ≤ r * ∫ z, ‖1/(z-x)*φ z‖ := by
  have hi := pole_test_integrable h.cont h.compact.isCompact (subset_tsupport _) x
  have hj : Integrable φ volume := h.cont.integrable_of_hasCompactSupport h.compact
  unfold poleMoment
  rw [← integral_const_mul,← integral_sub (hi.const_mul _) hj, ←integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul _) ?_
  filter_upwards [(volume : Measure ℂ).ae_ne x] with z hz
  change ‖(t-x) * (1/(z-x)*φ z) - φ z‖ ≤ _
  by_cases hφ : φ z = 0
  · simp [hφ]
  have he : (t-x) * (1/(z-x)*φ z) - φ z = (t-z) * (1/(z-x)*φ z) := by
    have hn := sub_ne_zero.mpr hz
    field_simp
    ring
  rw [he,norm_mul,norm_sub_rev]
  exact mul_le_mul_of_nonneg_right (by rw [←dist_eq_norm];exact h.supp hφ) (norm_nonneg _)

theorem DiskTest.moment_uniform (h : DiskTest φ t r B) (x : ℂ) :
    ‖(t-x) * poleMoment φ x - ∫ z, φ z‖ ≤ B * diskBound := by
  have hr := h.radius
  refine (h.moment_error x).trans ((mul_le_mul_of_nonneg_left (h.pole_norm x) hr.le).trans_eq ?_)
  field_simp

theorem DiskTest.moment_bound (h : DiskTest φ t r B) (hx : t ≠ x) :
    ‖poleMoment φ x‖ ≤ (2*B*diskBound) * ‖1/(t-x)‖ := by
  have he := (h.moment_uniform x)
  have h₁ := (norm_integral_le_integral_norm φ).trans h.mass
  have h₂ := norm_le_norm_sub_add ((t-x)*poleMoment φ x) (∫ z, φ z)
  rw [norm_mul] at h₂
  rw [one_div,norm_inv,← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hx))]
  linarith

theorem DiskTest.pole_off (h : DiskTest φ t r B) (hx : 2*r < ‖t-x‖) :
    (∫ z, ‖1/(z-x)*φ z‖) ≤ 2/‖t-x‖ * (B * diskBound) := by
  have hj : Integrable φ volume := h.cont.integrable_of_hasCompactSupport h.compact
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.mass (by positivity : 0 ≤ 2/‖t-x‖))
  rw [←integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hj.norm.const_mul _)
    (ae_of_all _ fun z => ?_)
  by_cases hz : φ z = 0
  · simp [hz]
  dsimp only
  rw [norm_mul]
  have h₀ := h.radius
  have hs := h.supp hz
  rw [mem_closedBall,dist_eq_norm,norm_sub_rev] at hs
  have h₁ := norm_sub_le_norm_sub_add_norm_sub t z x
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_div,norm_one,div_le_div_iff₀ (by linarith : 0 < ‖z-x‖) (by linarith : 0 < ‖t-x‖)]
  linarith

end HeunSpectralTrees.Energy
