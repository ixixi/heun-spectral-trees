module

public import HeunSpectralTrees.Selection.SectorArc

/-!
# A complementary component is determined by the two rays adjacent at infinity
-/

@[expose] public section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {ι : Type*} [Finite ι] [Nonempty ι]
    {Γ : ι → ℝ → ℂ}

theorem sector_identification (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hinj : Function.Injective Γ) (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hw : w ∈ rayComplement Γ) :
    ∃ i j, (i = j ∨ turnValue (Γ i) w < turnValue (Γ j) w) ∧
      ∀ w' ∈ rayComplement Γ, w' ∈ connectedComponentIn (rayComplement Γ) w ↔
        turnValue (Γ i) w - turnValue (Γ j) w = turnValue (Γ i) w' - turnValue (Γ j) w' := by
  let := Fintype.ofFinite ι
  obtain ⟨U,R,hR,hu,_,hc,he,hrep⟩ := sector_exterior hγ hinj hk hd hQ hm
  obtain ⟨z,hz,hzw⟩ := hrep w hw
  let B := fun i ↦ terminalDirection (Γ i)
  let A := fun i ↦ cutAngle (B i) (unitDirection z)
  have hv := direction_norm_one (norm_pos_iff.mp (hR.trans hz))
  have hne := (he z hz).mp (connectedComponentIn_subset _ _ hzw)
  have hB (l) : ‖B l‖ = 1 := ((hγ l).terminal_directions hk hd hQ hm).1
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ A Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ A Finset.univ_nonempty
  have hcut := end_cut hγ hk hd hQ hm hR hu hc he hw hz hzw i j
  refine ⟨i,j,?_,?_⟩
  · rcases (hi j (Finset.mem_univ _)).eq_or_lt with h|h
    · left
      have heq := congrArg phase h
      change phase (cutAngle (B i) _) = phase (cutAngle (B j) _) at heq
      rw [(cutAngle_spec (hB i) hv (hne i)).2.2,(cutAngle_spec (hB j) hv (hne j)).2.2] at heq
      exact hinj ((hγ i).eq_of_terminal (hγ j) hk hd hQ hm
        ((div_left_inj' (neg_ne_zero.mpr (norm_ne_zero_iff.mp
          (show ‖unitDirection z‖ ≠ 0 by rw [hv]; exact one_ne_zero)))).mp heq))
    · right
      rw [← sub_neg,hcut]
      exact sub_neg.mpr h
  intro w' hw'
  refine ⟨fun h ↦ (turnDifference_constant hγ hk hd hQ hm hw h i j).symm,?_⟩
  intro h
  obtain ⟨z',hz',hzw'⟩ := hrep w' hw'
  rw [hcut,end_cut hγ hk hd hQ hm hR hu hc he hw' hz' hzw' i j] at h
  obtain ⟨d,hd',havoid⟩ := sector_rotation hB hv
    (direction_norm_one (norm_pos_iff.mp (hR.trans hz'))) hne
    ((he z' hz').mp (connectedComponentIn_subset _ _ hzw'))
    (fun l ↦ hi l (Finset.mem_univ _)) (fun l ↦ hj l (Finset.mem_univ _)) h
  exact sector_arc hR hc he hz hz' hzw hzw' hd' havoid

end HeunSpectralTrees.Selection
