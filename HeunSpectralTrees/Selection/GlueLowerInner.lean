module

public import HeunSpectralTrees.Selection.GlueClosedRadius
public import HeunSpectralTrees.Selection.GlueSlice

/-!
# Strict sublevels at interior points
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z : ℂ} {r : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G : ℂ → ℂ}

theorem AdjacentPair.open_sector (h : AdjacentPair ξ t Γ) : IsOpen (pairSector Γ) := by
  obtain ⟨l,hl,_⟩ := h.tip
  rw [← h.component hl]
  exact (open_rayComplement h.ray h.pos (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) h.mult).connectedComponentIn

theorem AdjacentPair.regular_interior (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hz : z ∈ pairSector Γ) (hne : z ≠ a) :
    ∃ F c, (∀ᶠ w in 𝓝 z, flatBranch k (rootPolynomial ξ) t F w) ∧
      ∀ᶠ w in 𝓝 z, tipField a B G w * deriv F w = F w - c := by
  have ht : z ≠ t := fun e ↦ hz.1 true ⟨0,((h.ray true).1 _ le_rfl).trans e.symm⟩
  have hq : (rootPolynomial ξ).eval z ≠ 0 := by
    intro he
    exact mul_ne_zero (sub_ne_zero.mpr ht) (sub_ne_zero.mpr hne)
      (by rw [← hd.power z hz,he,mul_zero])
  obtain ⟨F,_,hf⟩ := regular_coordinate h.pos ht hq
  have ha : AnalyticAt ℂ F z := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hf.mono fun _ hx ↦ by obtain ⟨_,_,d,hd',_⟩ := hx.1; exact hd'.differentiableAt)

  have hF : ∀ᶠ w in 𝓝 z, flatBranch k (rootPolynomial ξ) t F w := by
    filter_upwards [hf,ha.eventually_analyticAt,continuousAt_id.eventually_ne ht,
      (rootPolynomial ξ).continuous.continuousAt.eventually_ne hq] with w hw hw' h₁ h₂
    exact ⟨h₁,h₂,hw',hw.2⟩
  obtain ⟨s,hs,hb⟩ := Metric.eventually_nhds_iff_ball.mp
    (hF.and (show ∀ᶠ w in 𝓝 z, w ∈ pairSector Γ from h.open_sector.mem_nhds hz))
  obtain ⟨c,hc⟩ := hd.field_constant h.pos isOpen_ball (convex_ball z s).isPreconnected
    ⟨z,mem_ball_self hs⟩ (fun _ hw ↦ (hb _ hw).2) (fun _ hw ↦ (hb _ hw).1)
  refine ⟨F,-c,hF,?_⟩
  filter_upwards [ball_mem_nhds z hs] with w hw
  rw [hc _ hw,sub_neg_eq_add]

theorem AdjacentPair.lower_interior (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hz : z ∈ pairSector Γ) (hr : 0 < r)
    (hlev : closedRadius k a (pairSector Γ) G z ≤ r) :
    OneLowerSide (lowerLevel (pairSector Γ) (closedRadius k a (pairSector Γ) G) r) z := by
  have hfc := h.radius_closed hd
  by_cases he : z = a
  · subst z
    apply OneLowerSide.of_mem (lowerLevel_open h.open_sector hfc r)
    exact ⟨hz,by rw [hd.radius_inner h.pos hz,(hd.radius_zero h.order).1]; exact hr⟩
  obtain ⟨F,c,hf,hc⟩ := h.regular_interior hd hz he
  refine OneLowerSide.of_flat convex_univ isOpen_univ (mem_univ c)
    hf.self_of_nhds.2.2.1 (hf.self_of_nhds.nonzero h.pos) ?_ ?_ hfc ⟨subset_closure hz,hlev⟩ hr
  · filter_upwards [h.open_sector.mem_nhds hz] with w hw
    exact iff_of_true hw (mem_univ _)
  · filter_upwards [hf.filter_mono nhdsWithin_le_nhds,hc.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hw hw' hu
    rw [hd.radius_inner h.pos hu,hd.radius_eq h.pos hu hw.1 hw.2.1 hw.2.2.2,hw']

end HeunSpectralTrees.Selection
