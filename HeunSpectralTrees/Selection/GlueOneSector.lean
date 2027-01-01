module

public import HeunSpectralTrees.Selection.GluePhysicalPower
public import HeunSpectralTrees.Selection.GlueOpenHalf

@[expose] public section

/-! # The physical sector, its unique principal root, and the flat differential equation -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.Finite HeunSpectralTrees.Finite.High.Strip

def Developed.oneSector (hp : Developed k 0 a Γ G P) (h : AdjacentPair ξ 0 Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) 0 a (pairSector Γ) B G) :
    OneSector k (seamWidth Γ) Γ where
  A := physical k Γ P false
  B := physical k Γ P true
  first := hp.open_half h hd false
  second := hp.open_half h hd true
  lower s _ := physical_real _ _ _ _ s
  upper s _ := physical_real _ _ _ _ s
  axis _ hs := hp.physical_axis h hd hs
  roof _ hs := hp.physical_roof h hd hs
  separate₁ _ hx _ hy := hp.physical_separate h hd (i := false) hx hy
  separate₂ _ hx _ hy := hp.physical_separate h hd (i := true) hx hy

theorem AdjacentPair.physical_sector (h : AdjacentPair ξ 0 Γ) :
    ∃ d : OneSector k (seamWidth Γ) Γ,
      d.A (sectorTip k (seamWidth Γ)) ∈ range ξ ∧
      (∀ z ∈ H k (sectorRadius k (seamWidth Γ)),
        d.A z * deriv d.A z ^ k = (rootPolynomial ξ).eval (d.A z)) ∧
      ∀ z ∈ conj '' H k (sectorRadius k (seamWidth Γ)),
        d.B z * deriv d.B z ^ k = (rootPolynomial ξ).eval (d.B z) := by
  obtain ⟨l,B,G,hd⟩ := h.development
  obtain ⟨F,K,ha⟩ := apex_chart h.pos h.mark
  obtain ⟨D,hD⟩ := h.apex_lines ha
  obtain ⟨P,hp,_⟩ := hD.developed h ha hd
  refine ⟨hp.oneSector h hd,⟨l,?_⟩,?_,?_⟩
  · have hm := model_tip h.order h.width.1.1 false
    exact (hp.physical_eq h hd hm hd.tip
      (hp.unfolding.tip.trans (modelMap_tip h.order h.width.1.1 false).symm)).symm

  · intro z hz
    exact (by simpa only [sub_zero] using hp.physical_power h hd (w := z) (i := false) hz :
      physical k Γ P false z * deriv (physical k Γ P false) z ^ k =
        (rootPolynomial ξ).eval (physical k Γ P false z))
  · intro z hz
    exact (by simpa only [sub_zero] using hp.physical_power h hd (w := z) (i := true) hz :
      physical k Γ P true z * deriv (physical k Γ P true) z ^ k =
        (rootPolynomial ξ).eval (physical k Γ P true z))

theorem adjacent_charts (k : ℕ) : AdjacentCharts k := by
  intro ξ Γ h
  obtain ⟨d,_⟩ := h.physical_sector
  exact ⟨d⟩

end HeunSpectralTrees.Selection
