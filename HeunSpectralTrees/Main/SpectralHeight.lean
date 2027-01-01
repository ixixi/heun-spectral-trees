module

public import HeunSpectralTrees.Main.Convergence
public import HeunSpectralTrees.Main.Laplacian

@[expose] public section

/-! # The distributional and pointwise formulas for the selected measure -/

noncomputable section
namespace HeunSpectralTrees
open Selection Geometry Periods MeasureTheory Polynomial Filter Metric
open scoped Topology Real

variable {k : ℕ} (A : Operator k) {μ : ProbabilityMeasure ℂ}

theorem spectral_height (hk : 1 < k)
    (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hw : Tendsto A.spectralMeasure atTop (𝓝 μ)) :
    (∀ z, potential μ z = ((metricHeight k (A.Q k) z - heightConstant k : ℝ) : EReal)) ∧
      ∀ p : ℂ → ℝ, HasCompactSupport p → ContDiff ℝ 2 p →
      (∫ z, metricHeight k (A.Q k) z * testLaplacian p z) =
        2*π * ∫ z, p z ∂(μ : Measure ℂ) := by
  obtain ⟨ν,hν,hpot,hs,hK,_⟩ := spectral_limit A hk hm
  obtain rfl : ν = μ := tendsto_nhds_unique hν hw
  rw [← hs] at hK
  obtain ⟨he,hi,h₀,_⟩ := spectral_height_identity A hm hK hpot
  constructor
  · intro z
    rw [potential_of_integrable (measure_singleton z) (hi z)]
    exact congrArg ((↑) : ℝ → EReal) (congrFun he z)
  · intro p hc hp
    have h := potential_laplacian hK (heightConstant k) hc hp
    simpa only [he,sub_add_cancel] using h

theorem weak_and_hausdorff (hk : 1 < k) (hm : ∀ z, (A.Q k).rootMultiplicity z < k) :
    ∃ μ : ProbabilityMeasure ℂ, Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      Tendsto (fun i => hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ)
        (spectralTree k (A.Q k))) atTop (𝓝 0) ∧
      (μ : Measure ℂ).support = spectralTree k (A.Q k) ∧
      (μ : Measure ℂ).support ⊆ convexHull ℝ ((A.Q k).rootSet ℂ) ∧
      (∀ z, potential μ z = ((metricHeight k (A.Q k) z - heightConstant k : ℝ) : EReal)) ∧
      ∀ p : ℂ → ℝ, HasCompactSupport p → ContDiff ℝ 2 p →
      (∫ z, metricHeight k (A.Q k) z * testLaplacian p z) =
        2*π * ∫ z, p z ∂(μ : Measure ℂ) := by
  obtain ⟨μ,hw,_,hs,_,hh,_,_,hc⟩ := spectral_limit A hk hm
  exact ⟨μ,hw,hh,hs,hc,spectral_height A hk hm hw⟩

end HeunSpectralTrees
