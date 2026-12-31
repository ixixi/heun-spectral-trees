module

public import HeunSpectralTrees.Selection.BarrierActions
public import HeunSpectralTrees.Selection.BarrierDimension

/-!
# Every component of the simple one-ray locus has a full tie in its closure
-/

@[expose] public section

open Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {X : Fin (k+1) → ℂ}

theorem full_tie (hk : 2 ≤ k) (hx : X ∈ oneRayRoots k) :
    ∃ Y ∈ closure (connectedComponentIn (oneRayRoots k) X), divisorProduct Y ≠ 0 ∧
      Nat.card {γ // IsShortestRay k (rootPolynomial Y) 0 γ} = k+1 := by
  obtain ⟨Y,hy,hd,hm⟩ := barrier_maximum hk hx
  have : Finite {γ // RayAt (Y,(0:ℂ)) γ} :=
    (shortestRay_count (by omega : 0 < k) (natDegree_rootPolynomial Y)
      (monic_rootPolynomial Y) (regular_multiplicity hk (divisor_ne_zero.mp hd).2)
      (divisor_nonroot hd)).2.1
  let := Fintype.ofFinite {γ // RayAt (Y,(0:ℂ)) γ}
  obtain ⟨A,ha,hs,he,hD,hh⟩ := barrier_actions hk hd
  exact ⟨Y,hy,hd,maximal_tie_card hy hd hm ha hs he hD hh⟩

end HeunSpectralTrees.Selection
