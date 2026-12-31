module

public import HeunSpectralTrees.Selection.JointLabels
public import HeunSpectralTrees.Selection.JointAdjacent

/-!
# Reduction of connectedness to the normalized full ties, without root labels
-/

@[expose] public section

open Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {U V : Set (Fin (k+1) → ℂ)}

theorem component_part (hk : 2 ≤ k) (hu : IsOpen U) (hv : IsOpen V)
    (hcov : coefficientsOfRoots '' oneRayRoots k ⊆ U ∪ V)
    (hdis : ¬ (coefficientsOfRoots '' oneRayRoots k ∩ (U ∩ V)).Nonempty)
    (hU : (coefficientsOfRoots '' oneRayRoots k ∩ U).Nonempty) :
    (coefficientsOfRoots '' normalizedTies k ∩ markedLimit U).Nonempty := by
  obtain ⟨_,⟨X,hx,rfl⟩,hxu⟩ := hU
  obtain ⟨Y,hy,hy'⟩ := component_at_tie hk hx
  refine ⟨_,mem_image_of_mem _ hy,mem_image_of_mem _ (closure_mono ?_ hy')⟩
  let C := connectedComponentIn (oneRayRoots k) X
  have hp := (isPreconnected_connectedComponentIn (F := oneRayRoots k) (x := X)).image
    coefficientsOfRoots (continuous_coefficientsOfRoots k).continuousOn
  have hc : coefficientsOfRoots '' C ⊆ coefficientsOfRoots '' oneRayRoots k :=
    image_mono (connectedComponentIn_subset _ _)
  rintro Z ⟨hz,hzc⟩
  refine ⟨hz,?_⟩
  by_contra hn
  have hv' := (hcov (hc (mem_image_of_mem _ hzc))).resolve_left hn
  obtain ⟨z,hz',hboth⟩ := hp U V hu hv (hc.trans hcov)
    ⟨_,mem_image_of_mem _ (mem_connectedComponentIn hx),hxu⟩
    ⟨_,mem_image_of_mem _ hzc,hv'⟩
  exact hdis ⟨z,hc hz',hboth⟩

theorem simple_origin_connected (hk : 2 ≤ k)
    (htie : IsPreconnected (coefficientsOfRoots '' normalizedTies k)) :
    IsPreconnected (coefficientsOfRoots '' oneRayRoots k) := by
  intro U V hu hv hcov hU hV
  by_contra hdis
  have hmu := component_part hk hu hv hcov hdis hU
  have hmv := component_part hk hv hu (by rwa [union_comm])
    (by rw [inter_comm V U]; exact hdis) hV
  have hm : coefficientsOfRoots '' normalizedTies k ⊆ markedLimit U ∪ markedLimit V := by
    rintro _ ⟨Y,hy,rfl⟩
    have hs : markedRoots k ⊆ markedPart U ∪ markedPart V := by
      intro Z hz
      rcases hcov (mem_image_of_mem _ hz.1) with h|h
      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨hz,h⟩
    have hm' := closure_mono hs (normalized_adjacent hk hy).1
    rw [closure_union] at hm'
    exact hm'.imp (mem_image_of_mem _) (mem_image_of_mem _)
  obtain ⟨_,⟨Y,hy,rfl⟩,hyu,hyv⟩ := isPreconnected_closed_iff.mp htie _ _
    (markedLimit_closed _) (markedLimit_closed _) hm hmu hmv
  have hi := (divisor_ne_zero.mp hy.1).2
  obtain ⟨S,hS,hc,hl⟩ := (normalized_adjacent hk hy).2
  have hm' (W) (h : coefficientsOfRoots Y ∈ markedLimit W) :
      (coefficientsOfRoots '' S ∩ W).Nonempty := by
    obtain ⟨Z,hz,hz',hw⟩ := mem_closure_iff_nhds.mp ((markedLimit_iff hi W).mp h) _ hl
    exact ⟨_,mem_image_of_mem _ (hz hz'),hw⟩
  have hs : coefficientsOfRoots '' S ⊆ coefficientsOfRoots '' oneRayRoots k := image_mono hS
  obtain ⟨z,hz,hboth⟩ := hc.image coefficientsOfRoots
    (continuous_coefficientsOfRoots k).continuousOn U V hu hv (hs.trans hcov)
    (hm' U hyu) (hm' V hyv)
  exact hdis ⟨z,hs hz,hboth⟩

end HeunSpectralTrees.Selection
