module

public import HeunSpectralTrees.Selection.GlueMapCompact
public import HeunSpectralTrees.Selection.GlueFibreLift
public import HeunSpectralTrees.Finite.ModelMap

@[expose] public section

/-! # The unique inverse over every point of the model away from a seam -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

theorem Developed.single_model (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hw : w ∈ modelSide k (seamWidth Γ) i) :
    SingleFibre (pairSector Γ) P (modelMap k (seamWidth Γ) i w) := by
  have hk := h.order
  have hl := h.width.1.1
  have hc := (model_convex hk hl i).isPreconnected.image _
    ((cont hk hl i).mono (show modelSide k (seamWidth Γ) i ⊆ _ from inter_subset_left))
  have h₀ : 0 ∈ modelMap k (seamWidth Γ) i '' modelSide k (seamWidth Γ) i :=
    ⟨_,model_tip hk hl i,modelMap_tip hk hl i⟩
  refine (hp.proper h hd).single_over hc ?_ h₀ (hp.single_tip h hd) _
    (mem_image_of_mem _ hw)
  rintro _ ⟨u,hu,rfl⟩ x hx he
  rcases h.border hx with hi|rfl|⟨j,s,hs,rfl⟩
  · exact hi
  · apply False.elim
    exact base_avoid hk hl i i hu (le_refl 0)
      (by rw [Complex.ofReal_zero,modelMap_zero,← he,hp.apex])
  · exact (base_avoid hk hl i j hu hs.le
      (he.symm.trans (hp.boundary h hd j hs.le))).elim

def physical (k : ℕ) (Γ : Bool → ℝ → ℂ) (P : ℂ → ℂ) (i : Bool) (w : ℂ) : ℂ :=
  if w.im = 0 then Γ i w.re
  else Function.invFunOn P (pairSector Γ) (modelMap k (seamWidth Γ) i w)

theorem physical_real (k : ℕ) (Γ : Bool → ℝ → ℂ) (P : ℂ → ℂ) (i : Bool) (s : ℝ) :
    physical k Γ P i s = Γ i s := by
  simp [physical]

theorem Developed.physical_in (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hw : w ∈ modelSide k (seamWidth Γ) i) :
    physical k Γ P i w ∈ pairSector Γ ∧
    P (physical k Γ P i w) = modelMap k (seamWidth Γ) i w := by
  rw [physical,ite_eq_right hw.2]
  exact Function.invFunOn_pos (ExistsUnique.exists (hp.single_model h hd hw))

theorem Developed.physical_eq (hp : Developed k t a Γ G P) (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hw : w ∈ modelSide k (seamWidth Γ) i)
    (hz : z ∈ pairSector Γ) (he : P z = modelMap k (seamWidth Γ) i w) :
    physical k Γ P i w = z :=
  ExistsUnique.unique (hp.single_model h hd hw) (hp.physical_in h hd hw) ⟨hz,he⟩

end HeunSpectralTrees.Selection
