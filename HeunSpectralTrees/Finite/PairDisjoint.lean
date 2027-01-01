module

public import HeunSpectralTrees.Finite.PairWidths
public import HeunSpectralTrees.Selection.RankArea

@[expose] public section

/-! # Different adjacent pairs have disjoint open sectors -/

namespace HeunSpectralTrees.Finite.Fan

open Selection Geometry MeasureTheory Set Filter Topology Real

noncomputable section

variable {k : ℕ} {Γ : Fin (k+1) → ℝ → ℂ} {X : Fin (k+1) → ℂ}
    {i j : Fin (k+1)} {w : ℂ} (h : Fan X Γ)

include h

theorem sector_open (i : Fin (k+1)) : IsOpen (pairSector (pairAt Γ i)) := by
  have hi := h.adjacent i
  obtain ⟨l,hl,_⟩ := hi.tip
  rw [← hi.component hl]
  exact (open_rayComplement hi.ray h.pos (natDegree_rootPolynomial X)
      (monic_rootPolynomial X) h.mult).connectedComponentIn

theorem unique_sector (hw : w ∈ rayComplement Γ)
    (hi : w ∈ pairSector (pairAt Γ i)) (hj : w ∈ pairSector (pairAt Γ j)) : i = j := by
  obtain ⟨a,b,hh⟩ := h.lifts
  let q (l : Fin (k+1)) := b l-turnValue (Γ l) w
  let m (l : Fin (k+1)) := q (l+1)+detour l-q l
  have huv (l : Fin (k+1)) : 0 ≤ m l ∧ (w ∈ pairSector (pairAt Γ l) → m l = 2*π) := by
    have hl := h.adjacent l
    have hr : w ∈ rayComplement (pairAt Γ l) := by
      intro j
      cases j <;> exact hw _
    have hg : a l+step k-a l ∈ Ioo (0:ℝ) (2*π) := by rw [add_sub_cancel_left]; exact h.arc
    have hd := natDegree_rootPolynomial X
    have hQ := monic_rootPolynomial X
    have h₀ := (hh l).2.order (hh l).1 (h.ray (l+1)) (h.ray l) h.pos hd hQ h.mult hg
    have ht := turnDifference_cases hl.ray hl.injective h.pos hd hQ h.mult hr
      (i := true) (j := false) (hh l).2 (hh l).1 hg
    change turnValue (Γ (l+1)) w-turnValue (Γ l) w = _ ∨
      turnValue (Γ (l+1)) w-turnValue (Γ l) w = _ at ht
    unfold m q
    rcases ht with ht|ht
    · refine ⟨by linarith,fun h' => ?_⟩
      have he : turnValue (Γ (l+1)) w < turnValue (Γ l) w := h'.2
      linarith [h₀.1]
    exact ⟨by linarith [Real.pi_pos],fun _ => by linarith⟩
  have hq : ∑ l, q (l+1) = ∑ l, q l := Equiv.sum_comp (Equiv.addRight 1) q
  have hs : ∑ l, m l = 2*π := by
    unfold m
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hq,add_sub_cancel_left]
    simp [detour]
  by_contra hn
  have ht : ∑ l ∈ ({i,j} : Finset _), m l ≤ ∑ l, m l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => (huv l).1
  rw [hs,Finset.sum_pair hn,(huv i).2 hi,(huv j).2 hj] at ht
  linarith [Real.pi_pos]

theorem sectors_disjoint (hn : i ≠ j) :
    Disjoint (pairSector (pairAt Γ i)) (pairSector (pairAt Γ j)) := by
  refine Set.disjoint_left.mpr fun w hi hj => ?_
  have hm := ((h.sector_open i).inter (h.sector_open j)).mem_nhds
    (show w ∈ _ ∩ _ from ⟨hi,hj⟩)
  obtain ⟨z,hz,hz'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Measure.measure_pos_of_mem_nhds volume hm).ne' (ae_restrict_of_ae
      (ae_rayComplement h.ray h.pos (natDegree_rootPolynomial X) h.mult))
  exact hn (h.unique_sector hz' hz.1 hz.2)

theorem separate (hn : i ≠ j) (hi : w ∈ closure (pairSector (pairAt Γ i)))
    (hj : w ∈ pairSector (pairAt Γ j)) : False := by
  obtain ⟨_,hx,hy⟩ := mem_closure_iff.mp hi _ (h.sector_open j) hj
  exact Set.disjoint_left.mp (h.sectors_disjoint hn) hy hx

end
end HeunSpectralTrees.Finite.Fan
