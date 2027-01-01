module

public import HeunSpectralTrees.Finite.HighRayEnd
public import HeunSpectralTrees.Finite.HighRayFrame

@[expose] public section

/-! # Strict orientation using the initial and terminal ray coefficients -/

namespace HeunSpectralTrees.Finite.High

open Geometry Set Filter Topology Real Polynomial

noncomputable section

variable {k : ℕ} {r : Radii k} {v : ℂ} {Γ : Fin (k+1) → ℝ → ℂ} {Q : Polynomial ℂ}

theorem Developing.ray_atlas (d : Developing r Γ v)
    (hγ : ∀ i, IsShortestRay k Q v (Γ i)) (hd : Q.natDegree = k+1) (hq : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hv : Q.eval v ≠ 0)
    (hs : StartsInOrder Γ v) (hc : r.sectors.cylinder = 1)
    (hb : RelativeEnd r.sectors.clock (r.pullback d.F) atBot)
    (ht : RelativeEnd r.sectors.clock (r.pullback d.F) atTop) :
    ∃ a : ℂ, Atlas r d.F a := by
  obtain ⟨a,ha,hl⟩ := initial_frame hγ r.hk0 hd hq hm hv hs
  refine ⟨a,ha,d.analytic,d.nonzero,d.matching,?_,?_⟩
  · exact fun i => d.strip_limit hb i (ray_departure_limit r.sectors (frames_ne ha i) (hl i))
  intro i
  obtain ⟨c,hn,he⟩ := ray_terminal_limit r.sectors.clock hc (frames_ne ha i) (hγ (i+1)) hd hq hm
  exact ⟨c,hn,d.strip_limit ht i he⟩

theorem Developing.orientation {q : Fin 6} (hq' : (constants q).HasOrder k)
    (hbox : Verified q (constants q).initial) (d : Developing r Γ v)
    (hγ : ∀ i, IsShortestRay k Q v (Γ i)) (hd : Q.natDegree = k+1) (hq : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hv : Q.eval v ≠ 0)
    (hs : StartsInOrder Γ v) (hc : r.sectors.cylinder = 1)
    (hb : RelativeEnd r.sectors.clock (r.pullback d.F) atBot)
    (ht : RelativeEnd r.sectors.clock (r.pullback d.F) atTop) :
    StrictPolygon (fun i => Selection.rayMoment (Γ i) v) := by
  obtain ⟨_,h⟩ := d.ray_atlas hγ hd hq hm hv hs hc hb ht
  exact strict_moments_of_atlas hq' hbox h d.starts

end
end HeunSpectralTrees.Finite.High
