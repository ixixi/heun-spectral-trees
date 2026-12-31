module

public import HeunSpectralTrees.Selection.GluePass

/-!
# A positive level without a local separation cannot be the first joining level
-/

@[expose] public section

open Filter Topology Set Metric

namespace HeunSpectralTrees.Selection

variable {U A : Set ℂ} {f : ℂ → ℝ} {x y : ℂ} {r : ℝ}

theorem level_separation (hf : ContinuousOn f (closure U))
    (hx : x ∈ lowerLevel U f r) (hy : y ∈ lowerLevel U f r)
    (hne : y ∉ connectedComponentIn (lowerLevel U f r) x)
    (hr : ∀ z ∈ closedLevel U f r, OneLowerSide (lowerLevel U f r) z) :
    ∃ A B : Set ℂ, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
      x ∈ A ∧ y ∈ B ∧ closedLevel U f r ⊆ A ∪ B := by
  let D := lowerLevel U f r
  let C := connectedComponentIn D x
  have hC : C ⊆ D := connectedComponentIn_subset _ _
  have hsep : Disjoint (closure C) (closure (D \ C)) := by
    apply disjoint_left.mpr
    intro z hz
    have hz' := closure_lowerLevel_subset hf r (closure_mono hC hz)
    exact (hr z hz').separate hz
  obtain ⟨A,B,ha,hb,h₁,h₂,hd⟩ := normal_separation isClosed_closure isClosed_closure hsep
  refine ⟨A,B,ha,hb,hd,h₁ (subset_closure (mem_connectedComponentIn hx)),
    h₂ (subset_closure ⟨hy,hne⟩),?_⟩
  have hD : D ⊆ C ∪ (D \ C) := by
    intro z hz
    by_cases h : z ∈ C
    · exact Or.inl h
    · exact Or.inr ⟨hz,h⟩
  intro z hz
  have hh := closure_mono hD (hr z hz).1
  rw [closure_union] at hh
  exact union_subset_union h₁ h₂ hh

theorem zero_separation
    (hy : y ∈ U) (hy' : f y = 0) (hne : y ≠ x)
    (hmin : ∀ᶠ z in 𝓝[≠] x, 0 < f z) :
    ∃ A B : Set ℂ, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
      x ∈ A ∧ y ∈ B ∧ closedLevel U f 0 ⊆ A ∪ B := by
  let K := closedLevel U f 0
  have h₁ : x ∉ closure (K \ {x}) := by
    intro h
    obtain ⟨u,hu,hu',hux⟩ := mem_closure_iff_nhds.mp h _
      (eventually_nhdsWithin_iff.mp hmin)
    exact (hu hux).not_ge hu'.2
  have hd : Disjoint {x} (closure (K \ {x})) := by simpa using h₁
  obtain ⟨A,B,ha,hb,ha',hb',hsep⟩ := normal_separation isClosed_singleton isClosed_closure hd
  refine ⟨A,B,ha,hb,hsep,ha' rfl,hb' (subset_closure ⟨⟨subset_closure hy,hy'.le⟩,hne⟩),?_⟩
  intro z h
  by_cases he : z = x
  · exact Or.inl (ha' he)
  · exact Or.inr (hb' (subset_closure ⟨h,he⟩))

theorem unique_zero_of_levels (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : ContinuousOn f (closure U)) (hp : ∀ r, IsCompact (closedLevel U f r))
    (hr : ∀ r > 0, ∀ z ∈ closedLevel U f r, OneLowerSide (lowerLevel U f r) z)
    (hx : x ∈ U) (hz : f x = 0) (hmin : ∀ᶠ z in 𝓝[≠] x, 0 < f z)
    (hy : y ∈ U) (hy' : f y = 0) : y = x := by
  by_contra hn
  obtain ⟨r,hr₀,hno,hsep⟩ := first_join ho hc hf hp hx hy hz
  rcases hr₀.eq_or_lt with h|h
  · subst r
    obtain ⟨A,B,ha,hb,hd,hx',hy'',hs⟩ := zero_separation hy hy' hn hmin
    exact hsep A B ha hb hd hx' hy'' hs
  obtain ⟨A,B,ha,hb,hd,hx',hy'',hs⟩ := level_separation hf ⟨hx,hz.trans_lt h⟩
    ⟨hy,hy'.trans_lt h⟩ hno (hr r h)
  exact hsep A B ha hb hd hx' hy'' hs

end HeunSpectralTrees.Selection
