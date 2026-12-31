module

public import HeunSpectralTrees.Selection.RankIntegral

/-!
# Variation over a regular time interval
-/

@[expose] public section

open Polynomial Filter Topology Set MeasureTheory
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : Marked k} {x y : ℝ} {γ : ℝ → ℂ}
    {U : Marked k × ℂ → ℂ}

theorem regular_variation (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0) (hx : 0 < x) (hxy : x ≤ y)
    (hu : ∀ t ∈ Icc x y, ∀ᶠ z in 𝓝 (p,γ t), AnalyticAt ℂ U z ∧
      deriv (fun w => U (z.1,w)) z.2 ^ k =
        (z.2-z.1.2) / (rootPolynomial z.1.1).eval z.2) (v : Marked k) :
    chartSpeed U p γ x ≠ 0 ∧ chartSpeed U p γ y = chartSpeed U p γ x ∧
    (∫ r in x..y, fieldVariation p v (γ r)) =
      (k:ℂ) * sampleShift U p v γ y - (k:ℂ) * sampleShift U p v γ x := by
  have he (r) (hr : r ∈ Icc x y) :
      ∀ᶠ z in 𝓝 (p,γ r), 1 * U z ^ 0 * verticalPartial U z.1 z.2 ^ k =
        (z.2-z.1.2)/(rootPolynomial z.1.1).eval z.2 := by
    filter_upwards [hu r hr] with z hz
    rw [pow_zero,one_mul,one_mul]
    exact hz.2
  have h (r) (hr : r ∈ Icc x y) := chart_speed_log hγ hk hm (hx.trans_le hr.1)
    (hu r hr).self_of_nhds.1 (he r hr)
  have hs : ContinuousOn (chartSpeed U p γ) (Icc x y) := fun r hr ↦
    (h r hr).1.continuousAt.continuousWithinAt
  have hf : (chartSpeed U p γ '' Icc x y).Finite := by
    apply (nthRootsFinset k (1:ℂ)).finite_toSet.subset
    rintro _ ⟨r,hr,rfl⟩
    apply (mem_nthRootsFinset hk _).mpr
    simpa using chart_speed_power hγ hk hm (hx.trans_le hr.1) (he r hr).self_of_nhds
  have hsub : (chartSpeed U p γ '' Icc x y).Subsingleton := Set.not_nontrivial_iff.mp fun hn ↦
    (isPreconnected_Icc.image _ hs).infinite_of_nontrivial hn hf
  refine ⟨(h x (left_mem_Icc.mpr hxy)).2.1,
    hsub (mem_image_of_mem _ (right_mem_Icc.mpr hxy)) (mem_image_of_mem _ (left_mem_Icc.mpr hxy)),?_⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (variation_interval hγ hk hm ht v hx.le hxy)
  rw [uIcc_of_le hxy]
  intro r hr
  exact sampleShift_derivative hγ hk hm (hx.trans_le hr.1)
    (hu r hr).self_of_nhds.1 (he r hr) v

end HeunSpectralTrees.Selection
