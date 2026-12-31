module
public import HeunSpectralTrees.Phase.Means
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A common mass and a residual mass for two adjacent angular intervals. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase
open Real

theorem split_mass {r s S D : ℝ} {z w : ℂ} (hs : 0 ≤ s) (hrs : s ≤ r)
    (hz : ‖z‖ ≤ S) (hzw : ‖z-w‖ ≤ D) :
    ‖(r:ℂ)*z-(s:ℂ)*w‖ ≤ (r-s)*S + s*D := by
  rw [show (r:ℂ)*z-(s:ℂ)*w = ((r-s:ℝ):ℂ)*z+(s:ℂ)*(z-w) by push_cast; ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hrs),abs_of_nonneg hs]
  exact add_le_add (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hrs))
    (mul_le_mul_of_nonneg_left hzw hs)

theorem mass_bound {r s R D : ℝ} {z w : ℂ} (hr : r ∈ Set.Icc 0 R) (hs : s ∈ Set.Icc 0 R)
    (hd : 0 ≤ D) (hz : ‖z‖ ≤ D) (hw : ‖w‖ ≤ D) (hzw : ‖z-w‖ ≤ D) :
    ‖(r:ℂ)*z-(s:ℂ)*w‖ ≤ R*D := by
  rcases le_total s r with h|h
  · refine (split_mass hs.1 h hz hzw).trans ?_
    rw [sub_mul,sub_add_cancel]
    exact mul_le_mul_of_nonneg_right hr.2 hd
  · rw [norm_sub_rev]
    rw [norm_sub_rev] at hzw
    refine (split_mass hr.1 h hw hzw).trans ?_
    rw [sub_mul,sub_add_cancel]
    exact mul_le_mul_of_nonneg_right hs.2 hd

theorem wave_diameter (x y : ℝ) : ‖wave x-wave y‖ ≤ 1450/1000 := by
  let c : ℂ := ((31/100:ℝ):ℂ)
  have h := norm_sub_le (wave x - c) (wave y - c)
  rw [sub_sub_sub_cancel_right] at h
  exact h.trans ((add_le_add (wave_disk x) (wave_disk y)).trans (by norm_num))

theorem wave_origin (x y : ℝ) : ‖wave x-wave y‖ ≤ |x|/2 + |y|/2 := by
  have h := norm_sub_le (wave x - 1) (wave y - 1)
  rw [sub_sub_sub_cancel_right] at h
  exact h.trans (add_le_add (wave_one x) (wave_one y))

theorem inhomogeneous {r s R a b P : ℝ} (hr : r ∈ Set.Icc 0 R) (hs : s ∈ Set.Icc 0 R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : a+b ≤ 2/P) :
    ‖(r:ℂ)*angularMean a (fun θ => Complex.exp (-Complex.I*θ)) -
      (s:ℂ)*angularMean (-b) (fun θ => Complex.exp (-Complex.I*θ))‖ ≤
      R * min (1450/1000) (max 1 (2*π/P)) := by
  rw [wave_eq,wave_eq]
  have one : 1 ≤ min (1450/1000:ℝ) (max 1 (2*π/P)) :=
    le_min (by norm_num) (le_max_left ..)
  refine mass_bound hr hs (zero_le_one.trans one)
    ((wave_unit _).trans one) ((wave_unit _).trans one)
    (le_min (wave_diameter ..) (le_max_of_le_right ?_))
  refine (wave_origin ..).trans ?_
  rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*π*a), mul_neg, neg_neg,
    abs_of_nonneg (by positivity : 0 ≤ 2*π*b)]
  calc
    _ = π*(a+b) := by ring
    _ ≤ π*(2/P) := mul_le_mul_of_nonneg_left hp Real.pi_pos.le
    _ = 2*π/P := by ring

end HeunSpectralTrees.Phase
