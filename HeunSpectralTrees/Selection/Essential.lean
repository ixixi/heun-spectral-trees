module

public import HeunSpectralTrees.Selection.SlopeRegion

/-!
# Discarding slopes absent from a neighborhood
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric

namespace HeunSpectralTrees.Selection

variable {U A : Set ℂ} {F : ℂ → ℂ} {x : ℂ}

theorem essential_slopes_near (ho : IsOpen U) (hx : x ∈ U)
    (hA : A.Finite) (hF : ∀ᵐ z ∂volume, z ∈ U → F z ∈ A) :
    ∃ (B : Set ℂ) (r : ℝ), B ⊆ A ∧ B.Nonempty ∧ (∀ a ∈ B, essentialSlope F x a) ∧
      0 < r ∧ ball x r ⊆ U ∧ ∀ᵐ z ∂volume, z ∈ ball x r → F z ∈ B := by
  let B := {a ∈ A | essentialSlope F x a}
  have hin (a : ℂ) (_ : a ∈ A) : ∀ᶠ r in 𝓝[>] (0:ℝ),
      ¬essentialSlope F x a → ∀ᵐ z ∂volume, z ∈ ball x r → F z ≠ a := by
    by_cases ha : essentialSlope F x a
    · exact Eventually.of_forall fun _ h ↦ (h ha).elim
    unfold essentialSlope at ha
    push Not at ha
    obtain ⟨r,hr,hzero⟩ := ha
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with s hs _
    have hn : ∀ᵐ z ∂volume, z ∉ ball x r ∩ {z | F z = a} := by
      simpa only [ae_iff, not_not,Set.ofPred_mem_eq] using nonpos_iff_eq_zero.mp hzero
    filter_upwards [hn] with z hz h
    exact fun h' ↦ hz ⟨ball_subset_ball (show s < r from hs).le h,h'⟩
  obtain ⟨t,ht,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  have hrad : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < t :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht))
  obtain ⟨r,⟨hr,hr'⟩,hall⟩ := (hrad.and ((eventually_all_finite hA).mpr hin)).exists
  have hb := (ball_subset_ball hr'.le).trans hs
  have hgood : ∀ᵐ z ∂volume, z ∈ ball x r → F z ∈ B := by
    have hf : ∀ᵐ z ∂volume, ∀ a ∈ A, ¬essentialSlope F x a → z ∈ ball x r → F z ≠ a := by
      refine (ae_ball_iff hA.countable).mpr fun a ha ↦ ?_
      by_cases h : essentialSlope F x a
      · exact ae_of_all _ fun _ hn ↦ (hn h).elim
      exact (hall a ha h).mono fun _ hz _ ↦ hz
    filter_upwards [hf,hF] with z hz hz' hn
    have hm := hz' (hb hn)
    exact ⟨hm,by_contra fun he ↦ hz _ hm he hn rfl⟩
  obtain ⟨z,hz,hz'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume x hr).ne' (ae_restrict_of_ae hgood)
  exact ⟨B,r,fun _ h ↦ h.1,⟨_,hz' hz⟩,fun _ h ↦ h.2,hr,hb,hgood⟩

end HeunSpectralTrees.Selection
