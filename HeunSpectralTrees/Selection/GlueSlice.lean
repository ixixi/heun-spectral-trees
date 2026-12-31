module

public import HeunSpectralTrees.Selection.GlueLower
public import HeunSpectralTrees.Selection.GlueBorder

/-!
# Lower sublevels in a flat coordinate
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {U W : Set ℂ} {F : ℂ → ℂ} {f : ℂ → ℝ} {z c : ℂ} {r : ℝ}

theorem OneLowerSide.of_flat (hw : Convex ℝ W) (ho : IsOpen W) (hc : c ∈ W)
    (ha : AnalyticAt ℂ F z) (hn : deriv F z ≠ 0)
    (hs : ∀ᶠ x in 𝓝 z, x ∈ U ↔ F x ∈ W)
    (he : ∀ᶠ x in 𝓝[U] z, f x = ‖F x-c‖)
    (hfc : ContinuousOn f (closure U)) (hz : z ∈ closedLevel U f r) (hr : 0 < r) :
    OneLowerSide (lowerLevel U f r) z := by
  have : (𝓝[U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz.1
  have hF := ha.continuousAt.tendsto
  have h₁ := hF.mono_left (show 𝓝[U] z ≤ 𝓝 z from nhdsWithin_le_nhds)
  have hy : F z ∈ closure W := mem_closure_of_tendsto h₁ (by
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hx'
    exact hx.mp hx')
  have hd : dist (F z) c ≤ r := by
    have h₂ := ((h₁.sub (tendsto_const_nhds (x := c))).norm).congr' (f₂ := f) (he.mono fun _ h ↦ h.symm)
    have hlim := (hfc _ hz.1).tendsto.mono_left (nhdsWithin_mono z subset_closure)
    rw [dist_eq_norm,← tendsto_nhds_unique hlim h₂]
    exact hz.2
  let g := ha.hasStrictDerivAt.localInverse F _ z hn
  have hg : AnalyticAt ℂ g (F z) := ha.analyticAt_localInverse hn
  have hl : ∀ᶠ y in 𝓝 z, g (F y) = y := ha.hasStrictDerivAt.eventually_left_inverse hn
  have hr' : ∀ᶠ y in 𝓝 (F z), F (g y) = y := ha.hasStrictDerivAt.eventually_right_inverse hn
  have ht := hg.continuousAt.tendsto
  rw [hl.self_of_nhds] at ht
  apply OneLowerSide.of_chart (hw.inter (convex_ball c r))
    (closure_convex_slice hw ho hc hy hr hd)
    (ht.mono_left nhdsWithin_le_nhds) (hF.mono_left nhdsWithin_le_nhds)
  · filter_upwards [hl.filter_mono nhdsWithin_le_nhds,hs.filter_mono nhdsWithin_le_nhds,
      he.filter_mono (nhdsWithin_mono z (show lowerLevel U f r ⊆ U from fun _ h ↦ h.1)),
      self_mem_nhdsWithin] with y hy hy' h₃ h₄
    exact ⟨hy,hy'.mp h₄.1,by rw [mem_ball,dist_eq_norm,← h₃]; exact h₄.2⟩
  · filter_upwards [hr'.filter_mono nhdsWithin_le_nhds,
      (ht.eventually hs).filter_mono nhdsWithin_le_nhds,
      (ht.eventually (eventually_nhdsWithin_iff.mp he)).filter_mono nhdsWithin_le_nhds,
      hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with y hy hy' h₃ h₄ hy₀
    have hu := hy'.mpr (by rw [hy]; exact hy₀.1)
    exact ⟨⟨hu,by rw [h₃ hu,hy,← dist_eq_norm]; exact hy₀.2⟩,
      h₄.continuousAt.continuousWithinAt⟩

end HeunSpectralTrees.Selection
