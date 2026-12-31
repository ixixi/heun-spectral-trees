module

public import HeunSpectralTrees.Selection.SectorTurn

/-!
# Relative angular displacements are constant in a complementary component
-/

@[expose] public section

open Polynomial Filter Topology Metric Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t z w : ℂ} {ι : Type*} {Γ : ι → ℝ → ℂ}

theorem turnDifference_constant (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hw : w ∈ rayComplement Γ) (hz : z ∈ connectedComponentIn (rayComplement Γ) w)
    (i j : ι) :
    turnValue (Γ i) z - turnValue (Γ j) z = turnValue (Γ i) w - turnValue (Γ j) w := by
  let f := fun y ↦ turnValue (Γ i) y - turnValue (Γ j) y
  let S := {y | f y = f w}
  have h (y) (hy : y ∈ rayComplement Γ) : ∀ᶠ v in 𝓝 y, f v = f y := by
    filter_upwards [turnValue_near (hγ i) hk hd hQ hm (hy i),
      turnValue_near (hγ j) hk hd hQ hm (hy j)] with v hv hv'
    unfold f
    rw [hv,hv',sub_sub_sub_cancel_right]
  have ho : w ∈ interior S := mem_interior_iff_mem_nhds.mpr (h w hw)
  have hsub : connectedComponentIn (rayComplement Γ) w ⊆ interior S := by
    apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      isOpen_interior ⟨w,mem_connectedComponentIn hw,ho⟩
    rintro y ⟨hy,hy'⟩
    have hh := h y (connectedComponentIn_subset _ _ hy')
    obtain ⟨u,hu,hu'⟩ := mem_closure_iff_nhds.mp hy _ hh
    have h' : f y = f w := hu.symm.trans (show u ∈ S from interior_subset hu')
    exact mem_interior_iff_mem_nhds.mpr (hh.mono fun _ e ↦ e.trans h')
  exact show z ∈ S from interior_subset (hsub hz)

end HeunSpectralTrees.Selection
