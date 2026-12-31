module

public import HeunSpectralTrees.Selection.SectorStraight
public import HeunSpectralTrees.Selection.SectorSegment

/-!
# A complementary component touching a ray touches its whole open arc
-/

@[expose] public section

open Polynomial Filter Topology Metric Set Complex
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

theorem closure_along_diameter {x w : ℂ} {F : ℂ → ℂ} {D : Set ℂ}
    (h₀ : F x = 0) (hF : AnalyticAt ℂ F x) (hd : deriv F x ≠ 0)
    (he : ∀ᶠ z in 𝓝 x, (F z).im ≠ 0 ↔ z ∈ D)
    (hx : x ∈ closure (connectedComponentIn D w)) :
    ∀ᶠ z in 𝓝 x, z ∉ D → z ∈ closure (connectedComponentIn D w) := by
  let G := hF.hasStrictDerivAt.localInverse F _ x hd
  have hg : AnalyticAt ℂ G 0 := h₀ ▸ hF.analyticAt_localInverse hd
  have hl : ∀ᶠ y in 𝓝 x, G (F y) = y := hF.hasStrictDerivAt.eventually_left_inverse hd
  have hr : ∀ᶠ y in 𝓝 0, F (G y) = y := h₀ ▸ hF.hasStrictDerivAt.eventually_right_inverse hd
  have hg₀ : G 0 = x := by rw [← h₀,hl.self_of_nhds]
  have ht := hg.continuousAt.tendsto
  rw [hg₀] at ht
  obtain ⟨r,hr₀,h⟩ := Metric.eventually_nhds_iff_ball.mp
    (hr.and (hg.eventually_analyticAt.and (ht.eventually he)))
  have hb : ∀ᶠ y in 𝓝 x, F y ∈ ball 0 r := hF.continuousAt.eventually
    (isOpen_ball.mem_nhds (by rw [h₀]; exact mem_ball_self hr₀))
  obtain ⟨y,⟨hy,hy',hy''⟩,hyw⟩ := mem_closure_iff_nhds.mp hx _ (hb.and (he.and hl))
  have hne := hy'.mpr (connectedComponentIn_subset _ _ hyw)
  filter_upwards [hb,he,hl] with z hz hz' hz'' hzd
  rw [← hz'']
  apply diameter_in_component_closure (G := G) (y := F y) (r := r)
  · exact fun v hv ↦ (h v hv).2.1.continuousAt.continuousWithinAt
  · intro v hv hi
    exact (h v hv).2.2.mp (by rwa [(h v hv).1])
  · exact hy
  · exact hne
  · rwa [hy'']
  · exact hz
  · exact not_not.mp (mt hz'.mp hzd)

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {ι : Type*} [Finite ι]
  {Γ : ι → ℝ → ℂ} {s : ℝ} {i : ι}

theorem incident_whole_ray (hγ : ∀ j, IsShortestRay k Q t (Γ j))
    (hinj : Function.Injective Γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s)
    (hc : Γ i s ∈ closure (connectedComponentIn (rayComplement Γ) w)) :
    ∀ r > 0, Γ i r ∈ closure (connectedComponentIn (rayComplement Γ) w) := by
  let K := connectedComponentIn (rayComplement Γ) w
  let S := Γ i ⁻¹' closure K
  have ho (u : ℝ) (hu : 0 < u) (hx : u ∈ S) : u ∈ interior S := by
    obtain ⟨F,h₀,hF,hn,he⟩ := straight_complement (i := i) hγ hinj hk hd hQ hm hu
    have h := closure_along_diameter h₀ hF hn he hx
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [((hγ i).2.1.tendsto u).eventually h] with r hr
    exact hr (fun hd' ↦ hd' i ⟨r,rfl⟩)
  have hS : IsClosed S := isClosed_closure.preimage (hγ i).2.1
  have h : Ioi (0:ℝ) ⊆ interior S := isPreconnected_Ioi.subset_of_closure_inter_subset
    isOpen_interior ⟨s,hs,ho s hs hc⟩ (fun u hu ↦ ho u hu.2
      (closure_minimal interior_subset hS hu.1))
  exact fun r hr ↦ (show r ∈ S from interior_subset (h hr))

theorem ray_component_unbounded [Nonempty ι] (hγ : ∀ j, IsShortestRay k Q t (Γ j))
    (hinj : Function.Injective Γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hw : w ∈ rayComplement Γ) (R : ℝ) :
    ∃ z ∈ connectedComponentIn (rayComplement Γ) w, R < ‖z‖ := by
  obtain ⟨j,u,hu,hc⟩ := component_meets_ray hγ hk hd hQ hm hw
  obtain ⟨s,hs,hs'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((hγ j).escape hk hd hQ hm).eventually (eventually_gt_atTop R))).exists
  have h := incident_whole_ray hγ hinj hk hd hQ hm hu hc s hs
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp h _
    ((isOpen_lt continuous_const continuous_norm).mem_nhds hs')
  exact ⟨z,hz',hz⟩

end HeunSpectralTrees.Selection
