module

public import HeunSpectralTrees.Finite.HighLength

@[expose] public section

/-! # Sector speeds as functions of log arclength -/

namespace HeunSpectralTrees.Finite.High.Strip

open Real Filter Topology

noncomputable section

variable {k : ℕ} {r : ℝ} (hk : 0 < k) (hr : 0 < r)

def chi (y : ℝ) := (stripMap hk hr).symm y

def radial (y : ℝ) := speed k r (chi hk hr y)

theorem radial_pos (y : ℝ) : 0 < radial hk hr y := speed_pos k hr _

theorem radial_lt (y : ℝ) : radial hk hr y < r := speed_lt hk hr _

theorem length_chi (y : ℝ) : arclength k r (chi hk hr y) = exp y := by
  have he : log (arclength k r (chi hk hr y)) = y := (stripMap hk hr).apply_symm_apply y
  simpa only [exp_log (arclength_pos hk hr _)] using congrArg exp he

theorem radial_le (y : ℝ) : radial hk hr y ≤ exp y := by
  rw [← length_chi hk hr]
  exact speed_le_length hk hr _

theorem radial_bot : Tendsto (radial hk hr) atBot (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_exp_atBot
    (fun y => (radial_pos hk hr y).le) (radial_le hk hr)

theorem dchi (y : ℝ) : HasDerivAt (chi hk hr) (exp y / radial hk hr y) y := by
  have hd : HasDerivAt (logLength k r)
      (radial hk hr y / exp y) (chi hk hr y) := by
    rw [← length_chi hk hr]
    exact dlogLength hk hr _
  have hc : ContinuousAt (chi hk hr) y := (stripMap hk hr).symm.continuous.continuousAt
  have h := hd.of_local_left_inverse hc (div_pos (radial_pos hk hr y) (exp_pos y)).ne'
    (Eventually.of_forall fun z => (stripMap hk hr).apply_symm_apply z)
  rw [inv_div] at h
  exact h

theorem dradial (y : ℝ) : HasDerivAt (radial hk hr)
    ((1-(radial hk hr y/r)^k)*exp y) y := by
  have he := (speed_derivative hk hr (chi hk hr y)).comp y (dchi hk hr y)
  convert he using 1
  · rfl
  · change _ = radial hk hr y*(1-(radial hk hr y/r)^k)*(exp y/radial hk hr y)
    have := radial_pos hk hr y
    field_simp

end
end HeunSpectralTrees.Finite.High.Strip
