module

public import HeunSpectralTrees.Selection.ChartBounds
public import HeunSpectralTrees.Selection.SlopeRegion

/-!
# The finite-slope transport lemma on the interior of a slope cone
-/

@[expose] public noncomputable section

open MeasureTheory Topology Filter Metric

namespace HeunSpectralTrees.Selection

variable {U A : Set ℂ} {F : ℂ → ℂ} {a x : ℂ}

theorem positiveBar_increasing (ho : IsOpen U)
    (hm : Measurable F) (hi : LocallyIntegrable F volume)
    (hA : A.Finite) (hvalues : ∀ᵐ z ∂volume, z ∈ U → F z ∈ A)
    (hb : PositiveBarOn F U) (v : ℂ) (hcone : v ∈ slopeCone A a) (hv : v ≠ 0) :
    IncreasingIn (slopeIndicator F a) v U := by
  intro p hc hp hn hs
  obtain ⟨r,hr,hsub⟩ := hc.isCompact.exists_cthickening_subset_open ho hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp (smallBump_tendsto.eventually (gt_mem_nhds hr))
  let G := fun i ↦ smoothField F (i+N)
  have hball (i : ℕ) (z : ℂ) (hz : z ∈ tsupport p) :
      closedBall z (smallBump (i+N)).rOut ⊆ U :=
    (closedBall_subset_closedBall (hN (i+N) (Nat.le_add_left _ _)).le).trans
      ((closedBall_subset_cthickening hz r).trans hsub)
  obtain ⟨R,hR⟩ := hA.isCompact.exists_bound_of_continuousOn ((continuous_id' (X := ℂ)).continuousOn)
  have hval : ∀ᵐ z ∂volume, z ∈ U → ‖F z‖ ≤ R ∧ (v*(F z-a)).re ≤ 0 :=
    hvalues.mono fun z hz hz' ↦ ⟨hR (F z) (hz hz'),hcone _ (hz hz')⟩
  have hbd (i : ℕ) (z : ℂ) (hz : z ∈ tsupport p) :=
    smoothField_bounds (i+N) hi hval (hball i z hz)
  have ht : ∀ᵐ z ∂volume, z ∈ tsupport p → Tendsto (fun i ↦ G i z) atTop (𝓝 (F z)) :=
    (ae_smoothField hi).mono fun _ h _ ↦ h.comp (tendsto_add_atTop_nat N)
  have h := increasing_slopeIndicator hA hv hcone hm
    (hvalues.mono fun _ hz h ↦ hz (hs h))
    (fun i ↦ (contDiff_smoothField (i+N) hi).continuous.measurable)
    (fun i _ _ ↦ (contDiff_smoothField (i+N) hi).contDiffAt)
    (fun i z hz ↦ (hbd i z hz).2)
    (fun i z hz ↦ smoothField_barDiff (i+N) hi hb (hball i z hz))
    (fun i z hz ↦ (hbd i z hz).1) ht
  exact h p hc hp hn Set.Subset.rfl

theorem finite_slope_cone (ho : IsOpen U) (hc : Convex ℝ U) (hx : x ∈ U)
    (hm : Measurable F) (hi : LocallyIntegrable F volume)
    (hA : A.Finite) (hvalues : ∀ᵐ z ∂volume, z ∈ U → F z ∈ A)
    (hb : PositiveBarOn F U) (ha : essentialSlope F x a) :
    ∀ᵐ y ∂volume, y ∈ U → y - x ∈ interior (slopeCone A a) → F y = a :=
  constant_on_slope_cone hm ho hc hx ha
    (positiveBar_increasing ho hm hi hA hvalues hb)

end HeunSpectralTrees.Selection
