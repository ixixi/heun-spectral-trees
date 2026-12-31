module

public import HeunSpectralTrees.Selection.GlueInitialWedge
public import HeunSpectralTrees.Selection.GlueLowerSeam

/-!
# The open angle contains the developed tip
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open scoped Real ComplexConjugate

variable {k : ℕ} {r L : ℝ} {V : Set ℂ}

theorem wedgeTip_inside (hk : 2 ≤ k) (hl : 0 < L) :
    wedgeTip k L ∈ initialWedge k := by
  have h : 0 < (wedgeTip k L).im := bothTips_side hk hl false
  refine ⟨h,?_⟩
  rw [← wedgeTip_angle k L,← mul_assoc,← phase_add,neg_add_cancel]
  simp [phase,h]

theorem log_leftEnd (h : V ⊆ initialWedge k) :
    Tendsto Complex.log (𝓝[V] 0) leftEnd := by
  have hh : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[V] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (continuous_norm.continuousWithinAt (x := (0:ℂ)) (s := V)).tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact norm_pos_iff.mpr (fun he ↦ (h hz).1.ne' (congrArg Complex.im he))
  apply tendsto_comap_iff.mpr
  simpa [Function.comp_def,Complex.log_re] using Real.tendsto_log_nhdsGT_zero.comp hh

theorem wedge_slice (hk : 2 ≤ k) (hl : 0 < L) (hr : 0 < r)
    (h : ‖(0:ℂ)-wedgeTip k L‖ ≤ r) :
    (0:ℂ) ∈ closure (initialWedge k ∩ ball (wedgeTip k L) r) :=
  closure_convex_slice (initialWedge_convex k) (initialWedge_open k) (wedgeTip_inside hk hl)
    (initialWedge_closure hk) hr (by rwa [dist_eq_norm])

end HeunSpectralTrees.Selection
