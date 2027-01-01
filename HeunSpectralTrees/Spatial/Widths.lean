module

public import HeunSpectralTrees.Spatial.MeanBounds
public import HeunSpectralTrees.Spatial.Comparison

@[expose] public section

/-! # Moving angular intervals, compared at the common reference width -/

namespace HeunSpectralTrees.Spatial

open Real Finite.High Phase Set

noncomputable section

variable {k : ℕ} (x : Sectors k)

def reference (t : ℝ) := min 1 (1/((k:ℝ)*x.p t))

def shiftSlope (t : ℝ) := 2*π^2/(3*((k:ℝ)*x.p t))

theorem initial_range (k : ℕ) : 1/((k:ℝ)+1) ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity,(div_le_one (by positivity)).mpr (by simp)⟩

theorem reference_ge (t : ℝ) : 1/((k:ℝ)+1) ≤ reference x t := by
  have hh : x.p t ≤ ((k:ℝ)+1)/k := x.mass.hp' t
  have h := (le_div_iff₀ x.hkR).mp hh
  exact le_min (initial_range k).2 (one_div_le_one_div_of_le (mul_pos x.hkR (x.hp t))
    (by linarith only [h]))

theorem reference_range (t : ℝ) : reference x t ∈ Icc 0 1 :=
  ⟨(initial_range k).1.trans (reference_ge x t), min_le_left _ _⟩

theorem ref_upper (t : ℝ) : mean (reference x t) ≤ mean (1/((k:ℝ)+1)) :=
  mean_anti (initial_range k) (reference_range x t) (reference_ge x t)

theorem width_ref (j : Fin (k+1)) (t : ℝ) (hw : width x j t ≤ 1) :
    width x j t ≤ reference x t :=
  le_min hw (div_le_div_of_nonneg_right (x.u_lt_one j t).le (mul_pos x.hkR (x.hp t)).le)

theorem width_bounds (j : Fin (k+1)) (t : ℝ) (hw : width x j t ≤ 1) :
    mean (reference x t) ≤ mean (width x j t) ∧
    mean (width x j t) ≤ mean (reference x t) + shiftSlope x t*(1-x.u j t) := by
  have hi := (width_pos x j t).le
  have hr := reference_range x t
  have hh := width_ref x j t hw
  refine ⟨mean_anti ⟨hi,hw⟩ hr hh,(mean_shift hi hh hr.2).trans ?_⟩
  have he : shiftSlope x t*(1-x.u j t) =
      2*π^2/3*(1/((k:ℝ)*x.p t) - width x j t) := by
    unfold shiftSlope width
    ring
  rw [he]
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_right _ _) _) (by positivity)

theorem width_cont (j : Fin (k+1)) : Continuous (width x j) := by
  have hc : Continuous (x.ρ j) := continuous_iff_continuousAt.mpr fun t =>
    (x.dρ j t).continuousAt
  have hs : Continuous x.s := continuous_iff_continuousAt.mpr fun t => (x.ds t).continuousAt
  have hp : Continuous x.p := continuous_iff_continuousAt.mpr fun t => (x.dp t).continuousAt
  exact (hc.div hs (fun t => (x.hs t).ne')).div (continuous_const.mul hp)
    (fun t => (mul_pos x.hkR (x.hp t)).ne')

theorem denominator_cont (r : Fin 6) : Continuous (denominator x r) := by
  have hp : Continuous x.mass.p := continuous_iff_continuousAt.mpr fun t =>
    (x.mass.dp t).continuousAt
  have hh : Continuous x.mass.H := continuous_iff_continuousAt.mpr fun t =>
    (x.mass.dH t).continuousAt
  have hr : Continuous x.mass.R := continuous_iff_continuousAt.mpr fun t =>
    (x.mass.dR t).continuousAt
  have hρ := (hp.mul hh).div hr (fun t => (x.mass.hR t).ne')
  have hg : Continuous (fun t => (x.mass.profile t).G) := hh.sub ((hr.mul ((continuous_const (y := (1:ℝ))).sub hp)).div hp (fun t => (x.hp t).ne'))
  exact (continuous_const.add ((continuous_const.mul (hr.pow 2)).mul
    (continuous_const.sub (hρ.div_const 2)))).add ((continuous_const.mul hg).div_const 2)

end
end HeunSpectralTrees.Spatial
