module

public import HeunSpectralTrees.Main.SimpleGeneric
public import HeunSpectralTrees.Main.ArmTree

/-! # The leaves of the embedded tree for generic simple configurations -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open MeasureTheory Set Geometry Polynomial

variable {k : ℕ} {ξ : Fin (k+1) → ℂ}

theorem leaf_ray_count (hk : 1 < k) (hξ : ξ ∈ leafConfigurations k) (i : Fin (k+1)) :
    Nat.card (LocalRay k (rootPolynomial ξ) (ξ i)) = 1 := by
  obtain ⟨γ,hγ,_⟩ := exists_shortestRay (by omega : 0 < k) (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) (injective_multiplicity hk hξ.1) (ξ i)
  let _ : Unique (LocalRay k (rootPolynomial ξ) (ξ i)) :=
    ⟨⟨⟨γ,hγ⟩⟩,fun δ => Subtype.ext (by_contra fun h => hξ.2 i ⟨δ.val,γ,δ.property,hγ,h⟩)⟩
  exact Nat.card_unique

theorem EmbeddedTree.generic_degree (hk : 1 < k) (hξ : ξ ∈ leafConfigurations k)
    {V : Set ℂ} {μ : Measure ℂ} (h : EmbeddedTree k (rootPolynomial ξ) μ V) (v : V) :
    Nat.card ((embeddedGraph k (rootPolynomial ξ) μ V).neighborSet v) = 1 ↔
      v.val ∈ (rootPolynomial ξ).roots.toFinset := by
  refine ⟨h.leaves v,fun hv => ?_⟩
  rw [h.degree]
  rw [roots_rootPolynomial,Multiset.mem_toFinset,Multiset.mem_coe,List.mem_ofFn] at hv
  obtain ⟨i,hi⟩ := hv
  rw [← hi]
  exact leaf_ray_count hk hξ i

end HeunSpectralTrees.Planar
