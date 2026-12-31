module

public import HeunSpectralTrees.Selection.FlatEnvelope
public import HeunSpectralTrees.Selection.LocalSupport

/-!
# The finite-slope lemma for convex flat charts
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Complex

namespace HeunSpectralTrees.Selection

variable {F : ℂ → ℂ} {H : ℂ → ℝ} {U A : Set ℂ}

theorem envelope_of_local_support (hc : Convex ℝ U) (hC : ContinuousOn H U)
    (hA : A.Finite) (hloc : ∀ x ∈ U, ∃ a ∈ A, ∀ᶠ y in 𝓝 x, H x + ((y-x)*a).re ≤ H y) :
    ∃ (B : Set ℂ) (c : ℂ → ℝ), B ⊆ A ∧ B.Finite ∧
      ∀ z ∈ U, IsGreatest ((fun a ↦ c a + (z*a).re) '' B) (H z) := by
  classical
  have hg (x : ℂ) (hx : x ∈ U) :
      ∃ a ∈ A, ∀ y ∈ U, H x + ((y-x)*a).re ≤ H y := by
    obtain ⟨a,ha,hl⟩ := hloc x hx
    exact ⟨a,ha,fun y hy ↦ global_support hc hC
      (fun z hz ↦ (hloc z hz).imp fun _ ht ↦ ht.2) hx hy hl⟩
  let B := {a ∈ A | ∃ x ∈ U, ∀ y ∈ U, H x + ((y-x)*a).re ≤ H y}
  have hsub : B ⊆ A := fun _ hb ↦ hb.1
  choose! z hz hs using fun a (ha : a ∈ B) ↦ ha.2
  let c := fun a ↦ H (z a) - (z a * a).re
  refine ⟨B,c,hsub,hA.subset hsub,fun x hx ↦ ?_⟩
  constructor
  · obtain ⟨a,ha,h⟩ := hg x hx
    have ha' : a ∈ B := ⟨ha,x,hx,h⟩
    refine ⟨a,ha',?_⟩
    change c a + (x*a).re = H x
    have h₁ := h (z a) (hz a ha')
    have h₂ := hs a ha' x hx
    rw [sub_mul,sub_re] at h₁ h₂
    unfold c
    linarith
  · rintro _ ⟨a,ha,rfl⟩
    have h := hs a ha x hx
    rw [sub_mul,sub_re] at h
    unfold c
    linarith

/-- Only used slopes are listed, avoiding values of minus infinity. -/
theorem flat_envelope (ho : IsOpen U) (hc : Convex ℝ U)
    (hm : Measurable F) (hi : LocallyIntegrable F volume)
    (hA : A.Finite) (hu : ∀ w ∈ A, ‖w‖ = 1)
    (hvalues : ∀ᵐ z ∂volume, z ∈ U → F z ∈ A)
    (hb : PositiveBarOn F U)
    (hH : LocallyIntegrable H volume) (hC : ContinuousOn H U)
    (hd : ChartDerivative H F U) :
    ∃ (B : Set ℂ) (c : ℂ → ℝ), B ⊆ A ∧ B.Finite ∧
      ∀ z ∈ U, IsGreatest ((fun a ↦ c a + (z*a).re) '' B) (H z) := by
  classical
  have hloc (x : ℂ) (hx : x ∈ U) :
      ∃ a ∈ A, ∀ᶠ y in 𝓝 x, H x + ((y-x)*a).re ≤ H y := by
    obtain ⟨B,hBA,_,⟨a,ha⟩,h⟩ := local_flat_envelope ho hx hm hi hA hu hvalues hb hH hC hd
    refine ⟨a,hBA ha,?_⟩
    filter_upwards [h] with y hy
    exact hy.2 ⟨a,ha,rfl⟩
  exact envelope_of_local_support hc hC hA hloc

end HeunSpectralTrees.Selection
