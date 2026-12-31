module

public import HeunSpectralTrees.Selection.GlueBoundary
public import Mathlib.Analysis.Complex.Convex

/-!
# Connected neighbourhoods on the interior side of a regular edge
-/

@[expose] public section

open Filter Topology Set Metric Polynomial Complex
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

def SidePatch (U : Set ℂ) (x : ℂ) : Prop :=
  ∀ N ∈ 𝓝 x, ∃ V ∈ 𝓝[U] x, IsOpen V ∧ IsPreconnected V ∧ V ⊆ U ∩ N

variable {D U V S T N : Set ℂ} {x u v : ℂ}

theorem two_pieces_in_component (hc : IsPreconnected S) (hs : S ⊆ D ∩ N)
    (ht : IsPreconnected T) (ht' : T ⊆ D ∩ N)
    (hd : ∀ᶠ y in 𝓝 x, y ∈ D → y ∈ S ∪ T)
    (hu : x ∈ closure (connectedComponentIn D u))
    (hv : x ∈ closure (connectedComponentIn D v))
    (hne : connectedComponentIn D u ≠ connectedComponentIn D v) :
    ∃ y, connectedComponentIn (D ∩ N) y ∈ 𝓝[connectedComponentIn D u] x ∧
      connectedComponentIn (D ∩ N) y ⊆ connectedComponentIn D u ∩ N := by
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hu _ hd
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hv _ hd
  have hy'' := hy (connectedComponentIn_subset _ _ hy')
  have hz'' := hz (connectedComponentIn_subset _ _ hz')
  have hsep {p q : ℂ} {A : Set ℂ} (ha : IsPreconnected A) (ha' : A ⊆ D ∩ N)
      (hp : p ∈ connectedComponentIn D u) (hq : q ∈ connectedComponentIn D v)
      (hp' : p ∈ A) (hq' : q ∈ A) : False := by
    apply hne
    have he := ha.subset_connectedComponentIn hp' (ha'.trans inter_subset_left) hq'
    rw [connectedComponentIn_eq hp,connectedComponentIn_eq hq,connectedComponentIn_eq he]
  refine ⟨y,?_,?_⟩
  · change ∀ᶠ a in 𝓝[connectedComponentIn D u] x, a ∈ connectedComponentIn (D ∩ N) y
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a ha ha'
    have ha'' := ha (connectedComponentIn_subset _ _ ha')
    rcases hy'' with hyS|hyT
    · have hzT := hz''.resolve_left (hsep hc hs hy' hz' hyS)
      exact hc.subset_connectedComponentIn hyS hs
        (ha''.resolve_right (fun h ↦ hsep ht ht' ha' hz' h hzT))
    · have hzS := hz''.resolve_right (hsep ht ht' hy' hz' hyT)
      exact ht.subset_connectedComponentIn hyT ht'
        (ha''.resolve_left (fun h ↦ hsep hc hs ha' hz' h hzS))
  · rw [connectedComponentIn_eq hy']
    exact subset_inter (connectedComponentIn_mono _ inter_subset_left)
      ((connectedComponentIn_subset _ _).trans inter_subset_right)

theorem straight_side (hD : IsOpen D) {F : ℂ → ℂ}
    (h₀ : F x = 0) (hF : AnalyticAt ℂ F x) (hn : deriv F x ≠ 0)
    (he : ∀ᶠ z in 𝓝 x, (F z).im ≠ 0 ↔ z ∈ D)
    (hu : x ∈ closure (connectedComponentIn D u))
    (hv : x ∈ closure (connectedComponentIn D v))
    (hne : connectedComponentIn D u ≠ connectedComponentIn D v) :
    SidePatch (connectedComponentIn D u) x := by
  intro N hN
  let G := hF.hasStrictDerivAt.localInverse F _ x hn
  have hg : AnalyticAt ℂ G 0 := h₀ ▸ hF.analyticAt_localInverse hn
  have hl : ∀ᶠ y in 𝓝 x, G (F y) = y := hF.hasStrictDerivAt.eventually_left_inverse hn
  have hr : ∀ᶠ y in 𝓝 0, F (G y) = y := h₀ ▸ hF.hasStrictDerivAt.eventually_right_inverse hn
  have hg₀ : G 0 = x := by rw [← h₀,hl.self_of_nhds]
  have ht := hg.continuousAt.tendsto
  rw [hg₀] at ht
  obtain ⟨r,hr₀,h⟩ := Metric.eventually_nhds_iff_ball.mp
    (hr.and (hg.eventually_analyticAt.and (ht.eventually
      (he.and (show ∀ᶠ y in 𝓝 x, y ∈ interior N from
        isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hN))))))
  have hb : ∀ᶠ y in 𝓝 x, F y ∈ ball 0 r := hF.continuousAt.eventually
    (isOpen_ball.mem_nhds (by rw [h₀]; exact mem_ball_self hr₀))
  let S := ball (0:ℂ) r ∩ {z : ℂ | z.im < 0}
  let T := ball (0:ℂ) r ∩ {z : ℂ | 0 < z.im}
  have hG : ContinuousOn G (ball 0 r) :=
    fun z hz ↦ (h z hz).2.1.continuousAt.continuousWithinAt
  have hS := ((convex_ball (0:ℂ) r).inter (convex_halfSpace_im_lt 0)).isPreconnected.image G
    (hG.mono inter_subset_left)
  have hT := ((convex_ball (0:ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected.image G
    (hG.mono inter_subset_left)
  have hmem (y : ℂ) (hy : y ∈ ball (0:ℂ) r) (hy' : y.im ≠ 0) :
      G y ∈ D ∩ interior N := by
    obtain ⟨he',_,hh,hm⟩ := h y hy
    exact ⟨hh.mp (by rwa [he']),hm⟩
  have hsub : ∀ᶠ z in 𝓝 x, z ∈ D → z ∈ (G '' S) ∪ (G '' T) := by
    filter_upwards [hb,he,hl] with z hz hz' hz'' hd
    rcases lt_or_gt_of_ne (hz'.mpr hd) with hlt|hgt
    · exact Or.inl ⟨_,⟨hz,hlt⟩,hz''⟩
    · exact Or.inr ⟨_,⟨hz,hgt⟩,hz''⟩
  obtain ⟨y,hy,hsub'⟩ := two_pieces_in_component hS
    (image_subset_iff.mpr fun _ hz ↦ hmem _ hz.1 (ne_of_lt hz.2)) hT
    (image_subset_iff.mpr fun _ hz ↦ hmem _ hz.1 (ne_of_gt hz.2)) hsub hu hv hne
  exact ⟨_,hy,(hD.inter isOpen_interior).connectedComponentIn,
    isPreconnected_connectedComponentIn,hsub'.trans (inter_subset_inter_right _ interior_subset)⟩

end HeunSpectralTrees.Selection
