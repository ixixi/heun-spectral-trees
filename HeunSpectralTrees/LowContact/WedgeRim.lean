module
public import HeunSpectralTrees.LowContact.Rim
public import HeunSpectralTrees.LowContact.Wedge
import Mathlib.Tactic.Linarith

/-! # The truncated half-sector has zero circulation for regular functions -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology


variable {T : ℂ} {R : ℝ}

theorem rim_regular (h : T.im ≠ 0) (hr : 0 ≤ R) {f : ℂ → ℂ}
    (hc : ContinuousOn f (closure (W T))) (hd : DifferentiableOn ℂ f (W T)) :
    rim f T R = 0 := by
  have hh := (convex_W T).closure
  have hi : DifferentiableOn ℂ f (interior (closure (W T))) := by rwa [interior_closed_W h]
  obtain ⟨w,hw⟩ := W_nonempty h
  have hw' : w ∈ interior (closure (W T)) := by rwa [interior_closed_W h]
  obtain ⟨F,hF⟩ := primitive hh hi
  have hb (u : ℝ) (hu : 0 ≤ u) : (u:ℂ) ∈ closure (W T) := by
    simpa [grid] using grid_closed h hu (left_mem_Icc.mpr zero_le_one)
  have ht (u : ℝ) (hu : 0 ≤ u) : T+u ∈ closure (W T) := by
    simpa [grid,add_comm] using grid_closed h hu (right_mem_Icc.mpr zero_le_one)
  have h₀ : (0:ℂ) ∈ closure (W T) := by simpa using hb 0 le_rfl
  have h₁ : T ∈ closure (W T) := by simpa using ht 0 le_rfl
  have hx := edge_regular hh hw' h₀ (hb R hr) hi hc hF
  have hy := edge_regular hh hw' (hb R hr) (ht R hr) hi hc hF
  have hu := edge_regular hh hw' h₀ h₁ hi hc hF
  have hv := edge_regular hh hw' h₁ (ht R hr) hi hc hF
  rw [rim,(hx.add hy).eq (hu.add hv)]
  ring

theorem side_ground (T : ℂ) (R t : ℝ) : side 0 R t=grid T (t*R) 0 := by simp [side,grid]
theorem side_roof (R t : ℝ) (T : ℂ) : side T (T+R) t=grid T (t*R) 1 := by
  simp [side,grid,add_comm]

theorem side_end (R t : ℝ) (T : ℂ) : side R (T+R) t=grid T R t := by simp [side,grid]
theorem side_axis (t : ℝ) (T : ℂ) : side 0 T t=grid T 0 t := by simp [side,grid]

end HeunSpectralTrees.LowContact.Hull
