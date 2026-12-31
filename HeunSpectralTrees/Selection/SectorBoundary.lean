module

public import HeunSpectralTrees.Selection.RankComponent
public import HeunSpectralTrees.Geometry.Meeting
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Incidence of a complementary component with a ray away from the apex
-/

@[expose] public section

open Polynomial Filter Topology Metric Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {ι : Type*} {Γ : ι → ℝ → ℂ}

theorem component_closed_in_open {D : Set ℂ} (hD : IsOpen D)
    {z : ℂ} (hz : z ∈ D) (hc : z ∈ closure (connectedComponentIn D w)) :
    z ∈ connectedComponentIn D w := by
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hc _
    (hD.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz))
  rw [connectedComponentIn_eq hy',← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hz

theorem component_meets_ray [Nonempty ι] [Finite ι]
    (hγ : ∀ i, IsShortestRay k Q t (Γ i)) (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hw : w ∈ rayComplement Γ) :
    ∃ i, ∃ s > 0, Γ i s ∈ closure (connectedComponentIn (rayComplement Γ) w) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ht : w ≠ t := fun h ↦ hw i ⟨0,((hγ i).1 _ le_rfl).trans h.symm⟩
  have hD := open_rayComplement hγ hk hd hQ hm
  have hP := (isConnected_compl_singleton_of_one_lt_rank (by simp) t).isPreconnected
  by_contra! h
  have hsub : {t}ᶜ ⊆ connectedComponentIn (rayComplement Γ) w := by
    apply hP.subset_of_closure_inter_subset hD.connectedComponentIn
      ⟨w,ht,mem_connectedComponentIn hw⟩
    rintro z ⟨hc,hz⟩
    refine component_closed_in_open hD ?_ hc
    rintro j ⟨s,rfl⟩
    rcases le_or_gt s 0 with hs|hs
    · exact hz ((hγ j).1 _ hs)
    · exact h j s hs hc
  have hx : Γ i 1 ∈ ({t}ᶜ : Set ℂ) := ((hγ i).regular hk hd hm zero_lt_one).1
  exact connectedComponentIn_subset _ _ (hsub hx) i ⟨1,rfl⟩

end HeunSpectralTrees.Selection
