module

public import HeunSpectralTrees.Selection.Active
public import HeunSpectralTrees.Selection.RegularPotential

/-!
# Active branches force support of the limiting measure
-/

@[expose] public noncomputable section

open Filter Topology MeasureTheory

namespace HeunSpectralTrees.Selection

variable {μ : ProbabilityMeasure ℂ} {w : ℂ} {H : ℂ → ℝ}

theorem active_mem_support (hK : IsCompact (μ : Measure ℂ).support)
    (he : logKernel μ =ᵐ[volume] H) (henv : FiniteEnvelopeAt H w)
    (ha : DistinctActiveAt H w) : w ∈ (μ : Measure ℂ).support := by
  by_contra hw
  obtain ⟨_,s,hs,hL⟩ := henv.local_lipschitz
  let B := interior s ∩ (μ : Measure ℂ).supportᶜ
  have hB : IsOpen B := isOpen_interior.inter Measure.isOpen_compl_support
  have hw' : w ∈ B := ⟨mem_interior_iff_mem_nhds.mpr hs,hw⟩
  have h₁ : ContinuousOn (logKernel μ) B :=
    fun _ hx ↦ (analyticAt_logKernel hK hx.2).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn H B := hL.continuousOn.mono (fun _ hx ↦ interior_subset hx.1)
  have he' := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure ℂ))
    (ae_restrict_of_ae he) hB h₁ h₂
  have hloc : logKernel μ =ᶠ[𝓝 w] H := by
    filter_upwards [hB.mem_nhds hw'] with z hz
    exact he' hz
  exact ha.not_differentiable ((analyticAt_logKernel hK hw).differentiableAt.congr_of_eventuallyEq
    hloc.symm)

end HeunSpectralTrees.Selection
