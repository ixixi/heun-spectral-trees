module

public import HeunSpectralTrees.Main.RayAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniform integrable domination at shrinking and expanding disks -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Set Filter Topology Metric

variable {φ : ℂ → ℂ} {x t : ℂ} {r B : ℝ}

def oscillation (φ : ℂ → ℂ) (t x : ℂ) : ℂ :=
  poleMoment φ x - 1/(t-x) * ∫ z, φ z

theorem oscillation_norm (φ : ℂ → ℂ) (hx : t ≠ x) :
    ‖oscillation φ t x‖ = ‖(t-x) * poleMoment φ x - ∫ z, φ z‖ * ‖1/(t-x)‖ := by
  rw [← norm_mul]
  congr 1
  unfold oscillation
  have h := sub_ne_zero.mpr hx
  field_simp

theorem DiskTest.oscillation_bound (h : DiskTest φ t r B) (hx : t ≠ x) :
    ‖oscillation φ t x‖ ≤ B * diskBound * ‖1/(t-x)‖ := by
  rw [oscillation_norm φ hx]
  exact mul_le_mul_of_nonneg_right (h.moment_uniform _) (norm_nonneg _)

variable {Φ : ℕ → ℂ → ℂ} {R : ℕ → ℝ}

theorem shrinking_oscillation (h : ∀ᶠ n in atTop, DiskTest (Φ n) t (R n) B)
    (hr : Tendsto R atTop (𝓝 0)) (hx : t ≠ x) :
    Tendsto (fun n => oscillation (Φ n) t x) atTop (𝓝 0) := by
  have he := (hr.const_mul 2)
  rw [mul_zero] at he
  have hl := (hr.mul_const (2/‖t-x‖ * (B * diskBound))).mul_const ‖1/(t-x)‖
  rw [zero_mul,zero_mul] at hl
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    fun _ => norm_nonneg _) ?_ hl)
  filter_upwards [h, he.eventually (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr hx)))]
    with n hn hr'
  rw [oscillation_norm (Φ n) hx]
  exact mul_le_mul_of_nonneg_right ((hn.moment_error _).trans
    (mul_le_mul_of_nonneg_left (hn.pole_off hr') hn.radius.le)) (norm_nonneg _)

theorem spreading_moment (h : ∀ᶠ n in atTop, DiskTest (Φ n) t (R n) B)
    (hr : Tendsto R atTop atTop) (x : ℂ) :
    Tendsto (fun n => poleMoment (Φ n) x) atTop (𝓝 0) := by
  have hl := (hr.const_div_atTop B).mul_const diskBound
  rw [zero_mul] at hl
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    fun _ => norm_nonneg _) ?_ hl)
  exact h.mono fun n hn => (norm_integral_le_integral_norm _).trans (hn.pole_norm x)

end HeunSpectralTrees.Energy
