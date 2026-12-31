module

public import HeunSpectralTrees.Selection.SectorRoots
public import HeunSpectralTrees.Selection.RankLinear

/-!
# Linear independence of ray moments at the actual roots
-/

@[expose] public section

open Polynomial Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t : ℂ} {ι : Type*} [Finite ι]
    {Γ : ι → ℝ → ℂ}

theorem rayMoment_rows (hγ : ∀ i, IsShortestRay k (rootPolynomial ξ) t (Γ i))
    (hinj : Function.Injective Γ) (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ht : (rootPolynomial ξ).eval t ≠ 0) :
    LinearIndependent ℂ (fun i j ↦ rayMoment (Γ i) (ξ j)) := by
  let := Fintype.ofFinite ι
  exact rayMoments_linearIndependent hγ hinj hk hm ht
    (fun _ hw ↦ sector_contains_root hγ hinj hk hm ht hw)

end HeunSpectralTrees.Selection
