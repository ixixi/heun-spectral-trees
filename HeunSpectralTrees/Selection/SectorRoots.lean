module

public import HeunSpectralTrees.Selection.SectorIdentify
public import HeunSpectralTrees.Selection.SectorPair
public import HeunSpectralTrees.Selection.RankVariation
import Mathlib.Tactic.Linarith

/-!
# Every component cut out by shortest rays contains a root
-/

@[expose] public section

open Polynomial Filter Topology Set
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t w : ℂ} {ι : Type*} [Finite ι]
    {Γ : ι → ℝ → ℂ}

theorem sector_contains_root
    (hγ : ∀ i, IsShortestRay k (rootPolynomial ξ) t (Γ i))
    (hinj : Function.Injective Γ) (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ht : (rootPolynomial ξ).eval t ≠ 0) (hw : w ∈ rayComplement Γ) :
    ∃ l, ξ l ∈ connectedComponentIn (rayComplement Γ) w := by
  have hξ (l) : ξ l ∈ rayComplement Γ := fun i ↦ rank_root_off_ray (hγ i) hk hm ht l
  cases isEmpty_or_nonempty ι with
  | inl he =>
    have hD : rayComplement Γ = univ := eq_univ_of_forall fun _ i ↦ isEmptyElim i
    rw [hD]
    exact ⟨0,isPreconnected_univ.subset_connectedComponentIn (mem_univ w) (Subset.refl _) (mem_univ _)⟩
  | inr hn =>
    have hd := natDegree_rootPolynomial ξ
    have hQ := monic_rootPolynomial ξ
    obtain ⟨i,j,h₁,h₂⟩ := sector_identification hγ hinj hk hd hQ hm hw
    by_cases hij : i = j
    · exact ⟨0,(h₂ _ (hξ 0)).mpr (by simp [hij])⟩
    obtain ⟨a,b,c,d,hA,hC,h⟩ := sector_pair (hγ i) (hγ j) (hinj.ne hij) hk hd hQ hm ht
    have hgap := hA.order hC (hγ i) (hγ j) hk hd hQ hm h
    have hw' := (turnDifference_cases hγ hinj hk hd hQ hm hw hA hC h).resolve_left
      (by linarith [hgap.1,h₁.resolve_left hij])
    obtain ⟨l,hl⟩ := hA.exists_turn_difference hC (hγ i) (hγ j) hk hd hQ hm
      (roots_rootPolynomial ξ)
      (fun l ↦ turnValue_spec (hγ i) hk hd hQ hm (hξ l i))
      (fun l ↦ turnValue_spec (hγ j) hk hd hQ hm (hξ l j)) (sub_pos.mp h.1)
    have hl' := (turnDifference_cases hγ hinj hk hd hQ hm (hξ l) hA hC h).resolve_left hl.ne
    exact ⟨l,(h₂ _ (hξ l)).mpr (hw'.trans hl'.symm)⟩

end HeunSpectralTrees.Selection
