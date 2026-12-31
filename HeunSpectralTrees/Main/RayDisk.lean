module

public import HeunSpectralTrees.Main.RayFubini
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform Cauchy bounds for a test supported on a disk -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Selection Set Filter Topology Metric

variable {φ : ℂ → ℂ} {x t : ℂ} {r B : ℝ}

def diskBound : ℝ :=
  volume.real (closedBall (0:ℂ) 1) + ∫ y, unitPole y

theorem diskBound_nonneg : 0 ≤ diskBound :=
  add_nonneg measureReal_nonneg (integral_nonneg fun y => (unitPole_bound y).2)

structure DiskTest (φ : ℂ → ℂ) (t : ℂ) (r B : ℝ) : Prop where
  radius : 0 < r
  bound : 0 ≤ B
  cont : Continuous φ
  supp : Function.support φ ⊆ closedBall t r
  size : ∀ z, ‖φ z‖ ≤ B / r^2

theorem DiskTest.compact (h : DiskTest φ t r B) : HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall t r) h.supp

theorem DiskTest.mass (h : DiskTest φ t r B) :
    (∫ z, ‖φ z‖) ≤ B * diskBound := by
  have hr := h.radius
  have h₀ : IntegrableOn (fun _ => B/r^2) (closedBall t r) (volume : Measure ℂ) :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have hi := h₀.integrable_indicator measurableSet_closedBall
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    hi (ae_of_all _ fun z => ?_)).trans ?_
  · by_cases hz : φ z = 0
    · simp only [hz,norm_zero]
      exact indicator_nonneg (fun _ _ => div_nonneg h.bound (sq_nonneg r)) _
    rw [indicator_of_mem (h.supp hz)]
    exact h.size z
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,
    Measure.addHaar_real_closedBall' volume t hr.le,Complex.finrank_real_complex,smul_eq_mul,
    show r^2 * volume.real (closedBall (0:ℂ) 1) * (B/r^2) =
      B * volume.real (closedBall (0:ℂ) 1) by field_simp]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (integral_nonneg fun y => (unitPole_bound y).2)) h.bound

theorem DiskTest.pole_norm (h : DiskTest φ t r B) (x : ℂ) :
    (∫ z, ‖1/(z-x)*φ z‖) ≤ (B/r) * diskBound := by
  have hr := h.radius
  have hb := h.bound
  let F := fun z : ℂ => ‖1/(z-x)*φ z‖
  let u := (t-x)/(r:ℂ)
  let χ := (closedBall u 1).indicator (fun _ => (1:ℝ))
  have hi : Integrable χ volume := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hj : Integrable unitPole volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (locallyIntegrable_invNorm.integrableOn_isCompact (isCompact_closedBall _ _))
  have hscale := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun z => F (x+z)) r (hR := hr.le)
  rw [Complex.finrank_real_complex,smul_eq_mul,integral_add_left_eq_self] at hscale
  change (∫ z, F z) ≤ _
  rw [(inv_mul_eq_iff_eq_mul₀ (sq_pos_of_pos hr).ne').mp hscale.symm,←integral_const_mul]
  have he : (∫ y, χ y) = volume.real (closedBall (0:ℂ) 1) := by
    unfold χ
    rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,mul_one,
      Measure.addHaar_real_closedBall_center]
  unfold diskBound
  rw [← he,← integral_add hi hj,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
    ((hi.add hj).const_mul _) (ae_of_all _ fun y => ?_)
  change r^2 * F (x+r • y) ≤ B/r * (χ y + unitPole y)
  by_cases hz : φ (x+r • y) = 0
  · simp only [F,hz,mul_zero,norm_zero]
    exact mul_nonneg (by positivity) (add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (unitPole_bound y).2)
  have hmem := h.supp hz
  rw [mem_closedBall,dist_eq_norm] at hmem
  have hn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h₁ : y ∈ closedBall u 1 := by
    rw [mem_closedBall,dist_eq_norm,show y-u = (x+r • y-t)/(r:ℂ) by
      unfold u; rw [Complex.real_smul];field_simp;ring,norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr,div_le_iff₀ hr,one_mul]
    exact hmem
  have h₂ : χ y = 1 := indicator_of_mem h₁ _
  rw [h₂]
  unfold F
  rw [norm_mul,norm_div,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    norm_one,one_div,mul_inv]
  calc
    _ ≤ r^2 * (r⁻¹ * ‖y‖⁻¹ * (B/r^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.size _) (by positivity)) (by positivity)
    _ = B/r * ‖y‖⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (unitPole_bound y).1 (by positivity)

end HeunSpectralTrees.Energy
