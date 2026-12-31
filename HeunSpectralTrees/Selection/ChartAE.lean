module

public import HeunSpectralTrees.Selection.ChartExtension

/-!
# Almost-everywhere identification of the continuous representative
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Polynomial Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t x : ℂ} {μ : ProbabilityMeasure ℂ}

theorem auxiliaryPotential_ae_near (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z)
    (ht : x ≠ t) (hq : Q.eval x ≠ 0) :
    ∃ S ∈ 𝓝 x, ∀ᵐ z ∂volume, z ∈ S → logKernel μ z = auxiliaryPotential μ z := by
  classical
  obtain ⟨r,f,hr,h₀,hf,hfi,hflat,hq',ht',_⟩ := regular_inverse hk ht hq
  let U := ball (0:ℂ) r
  let w := U.piecewise f (fun _ ↦ 0)
  have hw : Measurable w :=
    hf.continuousOn.measurable_piecewise continuous_const.continuousOn isOpen_ball.measurableSet
  have hwf (z : ℂ) (hz : z ∈ U) : w z = f z := Set.piecewise_eq_of_mem _ _ _ hz
  have hwf' (z : ℂ) (hz : z ∈ U) : f =ᶠ[𝓝 z] w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact (hwf y hy).symm
  have ha : AnalyticOnNhd ℂ w U := fun z hz ↦ (hf z hz).congr (hwf' z hz)
  have hi : InjOn w U := fun z hz y hy h ↦ hfi hz hy
    ((hwf z hz).symm.trans (h.trans (hwf y hy)))
  have hq'' (z : ℂ) (hz : z ∈ U) : Q.eval (w z) ≠ 0 := by rw [hwf z hz]; exact hq' z hz
  have hflat' (z : ℂ) (hz : z ∈ U) : deriv w z ^ k * (w z - t) = Q.eval (w z) := by
    rw [← (hwf' z hz).deriv_eq,hwf z hz,hflat z hz]
  have hder (z : ℂ) (hz : z ∈ U) : deriv w z ≠ 0 := by
    intro h
    apply hq'' z hz
    rw [← hflat' z hz,h,zero_pow hk.ne',zero_mul]
  let V := ball (0:ℂ) (r/2)
  have hsub : closure V ⊆ U :=
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
      (closedBall_subset_ball (half_lt_self hr))
  have hVU := subset_closure.trans hsub
  obtain ⟨W,_,_,hW,hW',_⟩ := auxiliary_envelope_compact hk hw ha hi hder hq'' hflat' hs he
    isOpen_ball (convex_ball _ _) ((isCompact_closedBall _ _).of_isClosed_subset
      isClosed_closure (closure_minimal ball_subset_closedBall isClosed_closedBall)) hsub
  have hval (z : ℂ) (hz : z ∈ V) : auxiliaryPotential μ (w z) = W z := by
    have hzt : w z ≠ t := by rw [hwf z (hVU hz)]; exact ht' z (hVU hz)
    rw [auxiliaryPotential_eq (auxiliary_regular hk hd hm hzt (hq'' z (hVU hz)) hs he).1]
    exact chart_regularValue (isOpen_ball.mem_nhds hz) (ha.mono hVU)
      (hder z (hVU hz)) hW.continuous.continuousAt hW'
  let N := {z ∈ V | logKernel μ (w z) ≠ W z}
  have hN : volume N = 0 := by
    have hnull := ae_iff.mp hW'
    apply measure_mono_null _ hnull
    exact fun _ hz h ↦ hz.2 (h hz.1)
  have hD : DifferentiableOn ℝ w N := fun z hz ↦
    ((ha z (hVU hz.1)).differentiableAt.restrictScalars ℝ).differentiableWithinAt
  have hn := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hD hN
  refine ⟨w '' V,?_,?_⟩
  · have hwu := mem_ball_self (x := (0:ℂ)) hr
    have hw₀ := (hwf 0 hwu).trans h₀
    rw [← hw₀,← (ha _ hwu).hasStrictDerivAt.map_nhds_eq (hder _ hwu)]
    exact image_mem_map (ball_mem_nhds _ (half_pos hr))
  · rw [ae_iff]
    refine measure_mono_null ?_ hn
    intro y hy
    change ¬ (y ∈ w '' V → logKernel μ y = auxiliaryPotential μ y) at hy
    obtain ⟨⟨z,hz,rfl⟩,hne⟩ := not_imp.mp hy
    exact ⟨z,⟨hz,fun h ↦ hne (h.trans (hval z hz).symm)⟩,rfl⟩

theorem auxiliaryPotential_ae (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    logKernel μ =ᵐ[volume] auxiliaryPotential μ := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  let X := {z : ℂ | z ≠ t ∧ Q.eval z ≠ 0}
  choose S hS h using fun z : X ↦ auxiliaryPotential_ae_near hk hd hm hs he z.property.1 z.property.2
  obtain ⟨T,hT,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun a : X ↦ interior (S a)) (fun _ ↦ isOpen_interior)
  have hh : ∀ᵐ x ∂volume, ∀ a ∈ T, x ∈ S a → logKernel μ x = auxiliaryPotential μ x :=
    (ae_ball_iff hT).mpr fun a _ ↦ h a
  have hne : ∀ᵐ z ∂volume, Q.eval z ≠ 0 := by
    have hzero := Q.roots.toFinset.finite_toSet.countable.measure_zero (volume : Measure ℂ)
    exact ae_iff.mpr (measure_mono_null (fun z hz ↦ Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hQ).mpr (not_not.mp hz))) hzero)
  filter_upwards [hh,hne,(volume : Measure ℂ).ae_ne t] with z hz h₁ h₂
  have hmem : z ∈ ⋃ a ∈ T, interior (S a) := by
    rw [hcover]
    exact mem_iUnion.mpr ⟨⟨z,h₂,h₁⟩,mem_interior_iff_mem_nhds.mpr (hS ⟨z,h₂,h₁⟩)⟩
  obtain ⟨a,ha,hza⟩ := mem_iUnion₂.mp hmem
  exact hz a ha (interior_subset hza)

end HeunSpectralTrees.Selection
