module

public import HeunSpectralTrees.Selection.GlueOrientation

/-!
# Local side assignment for the interior of a sector
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t x : ℂ} {s : ℝ} {i j : Bool}
    {Γ : Bool → ℝ → ℂ} {F G : ℂ → ℂ} {γ : ℝ → ℂ} {U : Set ℂ}

def HasSide (U : Set ℂ) (γ : ℝ → ℂ) (s : ℝ) (j : Bool) : Prop :=
  ∃ F, lineChart γ s F ∧ ∀ᶠ z in 𝓝[U] (γ s), F z ∈ sideHalf j

theorem HasSide.near (h : HasSide U γ s j) (hc : Continuous γ) :
    ∀ᶠ u in 𝓝 s, HasSide U γ u j := by
  obtain ⟨F,hF,he⟩ := h
  have hh := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he)
  filter_upwards [hF.near hc,(hc.tendsto s).eventually hh] with u hu hu'
  exact ⟨F,hu,eventually_nhdsWithin_iff.mpr hu'⟩

theorem HasSide.all_charts (h : HasSide U γ s j) (hc : Continuous γ)
    (hg : lineChart γ s G) : ∀ᶠ z in 𝓝[U] (γ s), G z ∈ sideHalf j := by
  obtain ⟨F,hF,he⟩ := h
  filter_upwards [he,(hg.unique hF hc).filter_mono nhdsWithin_le_nhds] with z hz hz'
  rwa [hz']

theorem HasSide.unique (h : HasSide U γ s j) (h' : HasSide U γ s i)
    (hc : Continuous γ) (hx : γ s ∈ closure U) : j = i := by
  have : (𝓝[U] (γ s)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  obtain ⟨F,hF,he⟩ := h
  obtain ⟨z,hz,hz'⟩ := (he.and (h'.all_charts hc hF)).exists
  cases j <;> cases i
  · rfl
  · exact False.elim (lt_asymm (show 0 < (F z).im from hz) hz')
  · exact False.elim (lt_asymm (show (F z).im < 0 from hz) hz')
  · rfl

theorem AdjacentPair.has_side (h : AdjacentPair ξ t Γ) (i : Bool) (hs : 0 < s) :
    ∃ j, HasSide (pairSector Γ) (Γ i) s j := by
  obtain ⟨F,hf,he⟩ := seam_coordinate (h.ray i) h.pos (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) h.mult hs
  have hl : lineChart (Γ i) s F := ⟨hf.self_of_nhds.2.2.1,hf.self_of_nhds.nonzero h.pos,
    he.mono fun _ h ↦ h.1⟩
  obtain ⟨V,hV,_,hc,hsub⟩ := (h.edge i s hs).2 _ ((h.straight hs hl).and hf)
  have hF : ContinuousOn F V := fun _ hz ↦
    (hsub hz).2.2.2.2.1.continuousAt.continuousWithinAt
  have hn (z) (hz : z ∈ V) : (F z).im ≠ 0 := (hsub hz).2.1.mpr (hsub hz).1.1
  have hh := hc.image F hF
  have hu : F '' V ⊆ sideHalf false ∪ sideHalf true := by
    rintro _ ⟨z,hz,rfl⟩
    exact lt_or_gt_of_ne (hn _ hz).symm
  by_cases ha : (F '' V ∩ sideHalf false).Nonempty
  · have hb : ¬(F '' V ∩ sideHalf true).Nonempty := by
      intro hb
      obtain ⟨w,_,hw,hw'⟩ := hh _ _ (sideHalf_open _) (sideHalf_open _) hu ha hb
      exact lt_asymm (show 0 < w.im from hw) hw'
    refine ⟨false,F,hl,?_⟩
    filter_upwards [hV] with z hz
    exact (hu (mem_image_of_mem _ hz)).resolve_right fun he ↦ hb ⟨_,mem_image_of_mem _ hz,he⟩
  · refine ⟨true,F,hl,?_⟩
    filter_upwards [hV] with z hz
    exact (hu (mem_image_of_mem _ hz)).resolve_left fun he ↦ ha ⟨_,mem_image_of_mem _ hz,he⟩

end HeunSpectralTrees.Selection
