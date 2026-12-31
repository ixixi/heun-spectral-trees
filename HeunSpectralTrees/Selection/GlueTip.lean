module

public import HeunSpectralTrees.Selection.GlueGap

/-!
# At a full tie each complementary component has exactly one root label
-/

@[expose] public section

open Filter Topology Set Polynomial
open scoped Classical Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t w : ℂ} {ι : Type*} [Finite ι]
    {Γ : ι → ℝ → ℂ}

theorem turn_injective (hγ : ∀ i, IsShortestRay k (rootPolynomial ξ) t (Γ i))
    (hinj : Function.Injective Γ) (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ht : (rootPolynomial ξ).eval t ≠ 0) (hw : w ∈ rayComplement Γ) :
    Function.Injective (fun i ↦ turnValue (Γ i) w) := by
  intro i j h
  by_contra hne
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  obtain ⟨a,b,c,d,hA,hC,hg⟩ := sector_pair (hγ i) (hγ j) (hinj.ne hne) hk hd hQ hm ht
  have hh := hA.order hC (hγ i) (hγ j) hk hd hQ hm hg
  have : Nonempty ι := ⟨i⟩
  change turnValue (Γ i) w = turnValue (Γ j) w at h
  rcases turnDifference_cases hγ hinj hk hd hQ hm hw hA hC hg with he|he <;>
    linarith [hh.1,hh.2]

theorem unique_sector_root (hγ : ∀ i, IsShortestRay k (rootPolynomial ξ) t (Γ i))
    (hinj : Function.Injective Γ) (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ht : (rootPolynomial ξ).eval t ≠ 0) (hfull : Nat.card ι = k+1)
    (hw : w ∈ rayComplement Γ) :
    ∃! l, ξ l ∈ connectedComponentIn (rayComplement Γ) w := by
  have : Nonempty ι := Nat.card_pos_iff.mp (show 0 < Nat.card ι by omega) |>.1
  let := Fintype.ofFinite ι
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ turnValue (Γ j) w) Finset.univ_nonempty
  obtain ⟨i,hi⟩ := unit_gap hγ hinj hk hm ht hfull j
  have hij : i ≠ j := by
    rintro rfl
    rw [crossedRoots_self] at hi
    contradiction
  have hlt : turnValue (Γ i) w < turnValue (Γ j) w :=
    (hj i (Finset.mem_univ _)).lt_of_ne ((turn_injective hγ hinj hk hm ht hw).ne hij)
  obtain ⟨l,hl⟩ := sector_contains_root hγ hinj hk hm ht hw
  have hmem (s) (hs : ξ s ∈ connectedComponentIn (rayComplement Γ) w) :
      s ∈ crossedRoots ξ (Γ i) (Γ j) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [← sub_neg,turnDifference_constant hγ hk (natDegree_rootPolynomial ξ)
      (monic_rootPolynomial ξ) hm hw hs i j]
    exact sub_neg.mpr hlt
  exact ⟨l,hl,fun s hs ↦ Finset.card_le_one.mp hi.le s (hmem s hs) l (hmem l hl)⟩

end HeunSpectralTrees.Selection
