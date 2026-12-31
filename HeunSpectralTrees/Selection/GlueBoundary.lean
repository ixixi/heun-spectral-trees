module

public import HeunSpectralTrees.Selection.SectorIdentify

/-!
# Incidence on both sides of a pair of rays
-/

@[expose] public section

open Filter Topology Set Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {γ : ℝ → ℂ} {Γ : Bool → ℝ → ℂ}

theorem single_ray_connected (hγ : IsShortestRay k Q t γ) (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    IsPreconnected (range γ)ᶜ := by
  let Δ : Unit → ℝ → ℂ := fun _ ↦ γ
  have hi : Function.Injective Δ := fun _ _ _ ↦ Subsingleton.elim _ _
  have he : (range γ)ᶜ = rayComplement Δ := by ext; simp [rayComplement,Δ]
  rw [he]
  by_cases h : (rayComplement Δ).Nonempty
  · obtain ⟨z,hz⟩ := h
    obtain ⟨i,j,_,heq⟩ := sector_identification (fun _ ↦ hγ) hi hk hd hQ hm hz
    have hsub : rayComplement Δ ⊆ connectedComponentIn (rayComplement Δ) z :=
      fun y hy ↦ (heq y hy).mpr (by simp)
    rw [Subset.antisymm hsub (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact isPreconnected_empty

theorem pair_incident (hγ : ∀ i, IsShortestRay k Q t (Γ i)) (hinj : Function.Injective Γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hw : w ∈ rayComplement Γ)
    (i : Bool) (s : ℝ) (hs : 0 < s) :
    Γ i s ∈ closure (connectedComponentIn (rayComplement Γ) w) := by
  have hD := open_rayComplement hγ hk hd hQ hm
  have hP := single_ray_connected (hγ (!i)) hk hd hQ hm
  by_contra hn
  have hsub : (range (Γ (!i)))ᶜ ⊆ connectedComponentIn (rayComplement Γ) w := by
    apply hP.subset_of_closure_inter_subset hD.connectedComponentIn
      ⟨w,hw (!i),mem_connectedComponentIn hw⟩
    rintro z ⟨hc,hz⟩
    apply component_closed_in_open hD _ hc
    intro j hj
    by_cases he : j = i
    · subst j
      obtain ⟨r,rfl⟩ := hj
      rcases le_or_gt r 0 with hr|hr
      · exact hz ⟨0,by rw [(hγ i).1 _ hr,(hγ (!i)).1 _ le_rfl]⟩
      exact hn (incident_whole_ray hγ hinj hk hd hQ hm hr hc s hs)
    · have : j = !i := by cases i <;> cases j <;> simp_all
      exact hz (this ▸ hj)
  have hv : Γ i s ∉ range (Γ (!i)) :=
    (avoid_other_rays (i := i) hγ hinj hk hd hQ hm hs).self_of_nhds (!i) (by simp)
  exact hn (subset_closure (hsub hv))

end HeunSpectralTrees.Selection
