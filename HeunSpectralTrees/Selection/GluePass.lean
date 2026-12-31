module

public import HeunSpectralTrees.Selection.GlueLevel
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# The least level at which paths can connect two zeros
-/

@[expose] public noncomputable section

open Filter Topology Set Metric

namespace HeunSpectralTrees.Selection

variable {U A : Set ℂ} {f : ℂ → ℝ} {x y : ℂ} {r : ℝ}

/-- The maximal value on any joining path is an admissible threshold. -/
def joinLevels (U : Set ℂ) (f : ℂ → ℝ) (x y : ℂ) : Set ℝ :=
  {r | JoinedIn {z ∈ U | f z ≤ r} x y}

theorem join_maximum (hf : ContinuousOn f (closure U))
    (h : JoinedIn A x y) (hs : A ⊆ U) : ∃ z ∈ A, f z ∈ joinLevels U f x y := by
  obtain ⟨γ,hγ⟩ := h
  have hm : range γ ⊆ A := range_subset_iff.mpr hγ
  obtain ⟨z,hz,hmax⟩ := (isCompact_range γ.continuous).exists_isMaxOn
    (range_nonempty γ) (hf.mono ((hm.trans hs).trans subset_closure))
  exact ⟨z,hm hz,γ,fun t ↦ ⟨hs (hγ t),hmax (mem_range_self _)⟩⟩

theorem upper_level_cover (hf : ContinuousOn f (closure U))
    (hp : ∀ r, IsCompact (closedLevel U f r)) (ha : IsOpen A)
    (hs : closedLevel U f r ⊆ A) : ∃ s > r, closedLevel U f s ⊆ A := by
  let K := closedLevel U f (r+1) \ A
  have hm : r < r+1 := by linarith
  by_cases hn : K.Nonempty
  · obtain ⟨z,hz,hmin⟩ := ((hp (r+1)).diff ha).exists_isMinOn hn
      (hf.mono fun _ hw ↦ hw.1.1)
    have hh : r < f z := lt_of_not_ge fun he ↦ hz.2 (hs ⟨hz.1.1,he⟩)
    obtain ⟨s,hs',hs''⟩ := exists_between hh
    refine ⟨s,hs',fun w hw ↦ ?_⟩
    by_contra h
    exact hs''.not_ge ((hmin (show w ∈ K from ⟨⟨hw.1,hw.2.trans
      (hs''.le.trans hz.1.2)⟩,h⟩)).trans hw.2)
  exact ⟨r+1,hm,fun z hz ↦ Classical.byContradiction fun hn' ↦ hn ⟨z,hz,hn'⟩⟩

theorem first_join (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : ContinuousOn f (closure U)) (hp : ∀ r, IsCompact (closedLevel U f r))
    (hx : x ∈ U) (hy : y ∈ U) (hz : f x = 0) :
    ∃ r ≥ 0, y ∉ connectedComponentIn (lowerLevel U f r) x ∧
      ∀ A B : Set ℂ, IsOpen A → IsOpen B → Disjoint A B →
        x ∈ A → y ∈ B → ¬closedLevel U f r ⊆ A ∪ B := by
  have hj := (ho.isConnected_iff_isPathConnected.mp ⟨⟨x,hx⟩,hc⟩).joinedIn _ hx _ hy
  obtain ⟨z,_,hz'⟩ := join_maximum hf hj Subset.rfl
  let S := joinLevels U f x y
  have hn : S.Nonempty := ⟨_,hz'⟩
  have hl : 0 ∈ lowerBounds S := fun r (hr : JoinedIn {z ∈ U | f z ≤ r} x y) ↦
    hz.symm.trans_le hr.mem.1.2
  let r := sInf S
  refine ⟨r,le_csInf hn hl,?_,?_⟩
  · intro hy'
    have hD := lowerLevel_open ho hf r
    let D := connectedComponentIn (lowerLevel U f r) x
    have hx' : x ∈ D := by
      apply mem_connectedComponentIn
      by_contra h
      rw [connectedComponentIn_eq_empty h] at hy'
      exact hy'
    have hpath := hD.connectedComponentIn.isConnected_iff_isPathConnected.mp
      (show IsConnected D from ⟨⟨x,hx'⟩,isPreconnected_connectedComponentIn⟩)
    obtain ⟨a,ha,ha'⟩ := join_maximum hf (hpath.joinedIn _ hx' _ hy')
      (fun _ hz ↦ (connectedComponentIn_subset _ _ hz).1)
    exact (connectedComponentIn_subset _ _ ha).2.not_ge (csInf_le ⟨_,hl⟩ ha')
  · intro A B ha hb hd hx' hy' hs
    obtain ⟨s,hs',hs''⟩ := upper_level_cover hf hp (ha.union hb) hs
    obtain ⟨q,hq,hq'⟩ := exists_lt_of_csInf_lt hn hs'
    obtain ⟨γ,hγ⟩ := (show JoinedIn {z ∈ U | f z ≤ q} x y from hq)
    have hm : range γ ⊆ A ∪ B := by
      rintro _ ⟨u,rfl⟩
      exact hs'' ⟨subset_closure (hγ u).1,(hγ u).2.trans hq'.le⟩
    obtain ⟨w,_,h₁,h₂⟩ := isPreconnected_range γ.continuous A B ha hb hm
      ⟨x,⟨0,γ.source⟩,hx'⟩ ⟨y,⟨1,γ.target⟩,hy'⟩
    exact disjoint_left.mp hd h₁ h₂

end HeunSpectralTrees.Selection
