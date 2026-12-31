module

public import HeunSpectralTrees.Selection.GlobalEnvelope
public import HeunSpectralTrees.Selection.ChartLipschitz
public import HeunSpectralTrees.Selection.ChartPole

/-!
# Finite envelopes for weak primitives
-/

@[expose] public noncomputable section

open MeasureTheory Complex

namespace HeunSpectralTrees.Selection

variable {F G : ℂ → ℂ} {H W : ℂ → ℝ} {U V A : Set ℂ}

theorem ChartDerivative.congr (hd : ChartDerivative H F U) (hs : V ⊆ U)
    (hH : ∀ᵐ z ∂volume, z ∈ V → H z = W z)
    (hF : ∀ᵐ z ∂volume, z ∈ V → F z = G z) : ChartDerivative W G V := by
  intro v p hc hp ht
  refine Eq.trans ?_ ((hd v p hc hp (ht.trans hs)).trans (congrArg Neg.neg ?_))
  · apply integral_congr_ae
    filter_upwards [hH] with z hz
    by_cases h : z ∈ tsupport p
    · rw [hz (ht h)]
    · simp [fderiv_of_notMem_tsupport ℝ h]
  · apply integral_congr_ae
    filter_upwards [hF] with z hz
    by_cases h : p z = 0
    · simp [h]
    rw [hz (ht (subset_tsupport _ h))]

theorem PositiveBarOn.congr (hb : PositiveBarOn F U) (hs : V ⊆ U)
    (hF : ∀ᵐ z ∂volume, z ∈ V → F z = G z) : PositiveBarOn G V := by
  intro p hc hp hn ht
  obtain ⟨b,hb',he⟩ := hb p hc hp hn (ht.trans hs)
  refine ⟨b,hb',Eq.trans ?_ he⟩
  apply integral_congr_ae
  filter_upwards [hF] with z hz
  change G z * barTest p z = F z * barTest p z
  by_cases h : barTest p z = 0
  · simp [h]
  rw [hz (ht (barTest_support p h))]

theorem weak_flat_envelope (ho : IsOpen U) (hc : Convex ℝ U)
    (hm : Measurable F) (hA : A.Finite) (hu : ∀ w ∈ A, ‖w‖ = 1)
    (hvalues : ∀ᵐ z ∂volume, z ∈ U → F z ∈ A) (hb : PositiveBarOn F U)
    (hi : IntegrableOn H U volume) (hd : ChartDerivative H F U) :
    ∃ (W : ℂ → ℝ) (B : Set ℂ) (c : ℂ → ℝ), LipschitzWith 1 W ∧
      (∀ᵐ z ∂volume, z ∈ U → H z = W z) ∧
      B ⊆ A ∧ B.Finite ∧ ∀ z ∈ U, IsGreatest ((fun a ↦ c a + (z*a).re) '' B) (W z) := by
  classical
  let G := U.indicator F
  let H₀ := U.indicator H
  have hmG : Measurable G := hm.indicator ho.measurableSet
  have heF : ∀ᵐ z ∂volume, z ∈ U → F z = G z :=
    ae_of_all _ fun _ hz ↦ (Set.indicator_of_mem hz F).symm
  have heH : ∀ᵐ z ∂volume, z ∈ U → H z = H₀ z :=
    ae_of_all _ fun _ hz ↦ (Set.indicator_of_mem hz H).symm
  have hvG : ∀ᵐ z ∂volume, z ∈ U → G z ∈ A := by
    filter_upwards [hvalues,heF] with z hz he hz'
    rw [← he hz']; exact hz hz'
  have hG : ∀ᵐ z ∂volume, z ∈ U → ‖G z‖ = 1 :=
    hvG.mono fun z hz hz' ↦ hu _ (hz hz')
  have hiG : LocallyIntegrable G volume := by
    refine (locallyIntegrable_const (1 : ℝ)).mono hmG.aestronglyMeasurable ?_
    filter_upwards [hG] with z hz
    by_cases h : z ∈ U
    · simp [hz h]
    · simp [G,h]
  have hiH : LocallyIntegrable H₀ volume :=
    ((integrable_indicator_iff ho.measurableSet).mpr hi).locallyIntegrable
  obtain ⟨W,hW,heW⟩ := chart_representative ho hc hiH
    (hd.congr Set.Subset.rfl heH heF) hG
  have hHW : ∀ᵐ z ∂volume, z ∈ U → H z = W z := by
    filter_upwards [heH,heW] with z h₁ h₂ hz
    exact (h₁ hz).trans (h₂ hz)
  obtain ⟨B,c,hB,hfin,hmax⟩ := flat_envelope ho hc hmG hiG hA hu hvG
    (hb.congr Set.Subset.rfl heF) hW.continuous.locallyIntegrable hW.continuous.continuousOn
    (hd.congr Set.Subset.rfl hHW heF)
  exact ⟨W,B,c,hW,hHW,hB,hfin,hmax⟩

end HeunSpectralTrees.Selection
