module

public import HeunSpectralTrees.Finite.HighLength

@[expose] public section

/-! # A global change of scale for log arclength -/

namespace HeunSpectralTrees.Finite.High.Strip

open Filter Topology

noncomputable section

structure Scale where
  v : ℝ → ℝ
  cap : ℝ
  positive : ∀ t, 0 < v t
  bounded : ∀ t, v t ≤ cap
  continuous : Continuous v

namespace Scale

variable (x : Scale)

def coordinate (y : ℝ) := ∫ t in (0:ℝ)..y, (x.v t)⁻¹

theorem derivative (y : ℝ) : HasDerivAt x.coordinate (x.v y)⁻¹ y := by
  have hc : Continuous (fun t => (x.v t)⁻¹) := x.continuous.inv₀ (fun t => (x.positive t).ne')
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem increasing : StrictMono x.coordinate :=
  strictMono_of_hasDerivAt_pos x.derivative fun y => inv_pos.mpr (x.positive y)

theorem excess : Monotone (fun y => x.coordinate y - x.cap⁻¹*y) := by
  refine monotone_of_hasDerivAt_nonneg (fun y =>
    (x.derivative y).fun_sub ((hasDerivAt_id' y).const_mul x.cap⁻¹)) ?_
  intro y
  change 0 ≤ (x.v y)⁻¹ - x.cap⁻¹*1
  rw [mul_one]
  apply sub_nonneg.mpr
  simpa only [one_div] using one_div_le_one_div_of_le (x.positive y) (x.bounded y)

theorem cap_pos : 0 < x.cap := (x.positive 0).trans_le (x.bounded 0)

theorem top : Tendsto x.coordinate atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (inv_pos.mpr x.cap_pos))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
  have h := x.excess hy
  have he : x.coordinate 0 = 0 := by simp [coordinate]
  change x.cap⁻¹*y ≤ _
  linarith only [h,he]

theorem bot : Tendsto x.coordinate atBot atBot := by
  refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot (inv_pos.mpr x.cap_pos))
  filter_upwards [eventually_le_atBot (0:ℝ)] with y hy
  have h := x.excess hy
  have he : x.coordinate 0 = 0 := by simp [coordinate]
  change _ ≤ x.cap⁻¹*y
  linarith only [h,he]

def iso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective x.coordinate x.increasing
    ((continuous_iff_continuousAt.mpr (fun t => (x.derivative t).continuousAt)).surjective x.top x.bot)

theorem inverse (t : ℝ) : HasDerivAt x.iso.symm (x.v (x.iso.symm t)) t := by
  have h := (x.derivative (x.iso.symm t)).of_local_left_inverse
    (g := x.iso.symm) x.iso.symm.continuous.continuousAt
    (inv_pos.mpr (x.positive _)).ne' (Eventually.of_forall x.iso.apply_symm_apply)
  rw [inv_inv] at h
  exact h

end Scale
end
end HeunSpectralTrees.Finite.High.Strip
