module

public import HeunSpectralTrees.Selection.GlueBorder

/-!
# Local development at a seam and the radial limit
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a : ℂ} {s : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G : ℂ → ℂ}

theorem AdjacentPair.seam_chart (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (i : Bool) (hs : 0 < s) :
    ∃ F, lineChart (Γ i) s F ∧
      (∀ᶠ y in 𝓝 (Γ i s), flatBranch k (rootPolynomial ξ) t F y) ∧
      ∀ᶠ y in 𝓝[pairSector Γ] (Γ i s),
        tipField a B G y * deriv F y = F y - bothTips k (seamWidth Γ) i := by
  obtain ⟨F,hF,he⟩ := seam_coordinate (h.ray i) h.pos (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) h.mult hs
  have h₀ := hF.self_of_nhds
  obtain ⟨hx,hp⟩ := h.edge i s hs
  obtain ⟨c,hc⟩ := hd.field_extension h.pos hx hp hF
  have ht := innerTrace_eq (F := fun z ↦ (F z + c) / deriv F z) (D := tipField a B G)
    hx ((h₀.2.2.1.continuousAt.add continuousAt_const).div
      h₀.2.2.1.deriv.continuousAt (h₀.nonzero h.pos)) hc
  have hsol := h.constants hd i s hs
  rw [ht,he.self_of_nhds.1,div_div,he.self_of_nhds.2,div_one] at hsol
  have heq := add_left_cancel hsol
  refine ⟨F,⟨h₀.2.2.1,h₀.nonzero h.pos,he.mono (fun _ hh ↦ hh.1)⟩,hF,?_⟩
  filter_upwards [hc,hF.filter_mono nhdsWithin_le_nhds] with z hz hz'
  rw [hz,div_mul_cancel₀ _ (hz'.nonzero h.pos),heq,sub_eq_add_neg]

theorem AdjacentPair.radius_seam (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (i : Bool) (hs : 0 < s) :
    Tendsto (tipRadius k a G) (𝓝[pairSector Γ] (Γ i s))
      (𝓝 ‖(s:ℂ)-bothTips k (seamWidth Γ) i‖) := by
  obtain ⟨F,hf,he,hc⟩ := h.seam_chart hd i hs
  rw [← hf.2.2.self_of_nhds]
  apply (hf.1.continuousAt.continuousWithinAt.tendsto.sub tendsto_const_nhds).norm.congr'
  filter_upwards [hc,he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hz' hz''
  rw [hd.radius_eq h.pos hz'' hz'.1 hz'.2.1 hz'.2.2.2,hz]

end HeunSpectralTrees.Selection
