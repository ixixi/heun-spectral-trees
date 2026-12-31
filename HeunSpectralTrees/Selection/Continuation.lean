module

public import HeunSpectralTrees.Selection.DiskLimit

/-!
# Continuation of convergence along a complex line
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Polynomial Real

namespace HeunSpectralTrees.Selection

/-- A sequence of zero-free polynomials of degree at most dᵢ. Normalized real logarithms
which converge to a real analytic function near the center converge on the entire disk. -/
theorem continue_log_polynomials {r : ℝ} {p : ℕ → ℂ[X]} {d : ℕ → ℕ} {U : ℂ → ℝ}
    (hr : 0 < r) (hd : ∀ i, 0 < d i) (hp : ∀ i, (p i).natDegree ≤ d i)
    (hne : ∀ᶠ i in atTop, ∀ z : ℂ, ‖z‖ < r → (p i).eval z ≠ 0)
    (hU : AnalyticOnNhd ℝ U (ball 0 r))
    (hlim : ∀ᶠ z in 𝓝 (0 : ℂ), Tendsto
      (fun i ↦ log ‖(p i).eval z‖ / d i) atTop (𝓝 (U z))) :
    ∀ z : ℂ, ‖z‖ < r → Tendsto
      (fun i ↦ log ‖(p i).eval z‖ / d i) atTop (𝓝 (U z)) := by
  let ν (i : ℕ) := zeroMeasure ((p i).reflect (d i))
  have hν : ∀ᶠ i in atTop, (ν i : Measure ℂ) (closedBall 0 r⁻¹)ᶜ = 0 := by
    filter_upwards [hne] with i hi
    exact reciprocal_concentration (hd i) (hp i) hr hi
  have hc := compact_probabilities_on (isCompact_closedBall (0 : ℂ) r⁻¹)
  intro z hz
  refine tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
  obtain ⟨μ,hμ,κ,hκ,hw⟩ := hc.tendsto_subseq' (x := ν ∘ ψ) (hψ.eventually hν).frequently
  have hψκ := hψ.comp hκ.tendsto_atTop
  let V (s : ℂ) := U 0 + (diskPrimitive μ s).re
  have hV : AnalyticOnNhd ℝ V (ball 0 r) :=
    fun s hs ↦ analyticAt_const.add (analytic_re_diskPrimitive hμ s hs)
  have hl (s : ℂ) (hs : ‖s‖ < r) : Tendsto
      (fun i ↦ log ‖(p (ψ (κ i))).eval s‖ / d (ψ (κ i))) atTop (𝓝 (V s)) := by
    have hh := tendsto_re_diskPrimitive hw hμ (hψκ.eventually hν) hs
    refine ((hlim.self_of_nhds.comp hψκ).add hh).congr' ?_
    filter_upwards [hψκ.eventually hne] with i hi
    exact (reciprocal_re_diskPrimitive (hd _) (hp _) hi hs).symm
  have hVU : V =ᶠ[𝓝 0] U := by
    filter_upwards [hlim, ball_mem_nhds (0 : ℂ) hr] with s hs hs'
    rw [mem_ball, dist_zero_right] at hs'
    exact tendsto_nhds_unique (hl s hs') (hs.comp hψκ)
  have he := hV.eqOn_of_preconnected_of_eventuallyEq hU (convex_ball 0 r).isPreconnected
    (mem_ball_self hr) hVU
  rw [← he (show z ∈ ball 0 r by rwa [mem_ball, dist_zero_right])]
  exact ⟨κ,hl z hz⟩

end HeunSpectralTrees.Selection
