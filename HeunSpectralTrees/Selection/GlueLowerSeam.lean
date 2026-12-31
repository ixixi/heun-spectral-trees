module

public import HeunSpectralTrees.Selection.GlueClosedRadius
public import HeunSpectralTrees.Selection.GlueSlice

/-!
# Strict sublevels at every point of a positive seam
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open scoped ComplexConjugate

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z : ℂ} {r s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G : ℂ → ℂ}

theorem bothTips_side (hk : 2 ≤ k) (hl : 0 < L) (i : Bool) :
    bothTips k L i ∈ sideHalf i := by
  have h := congrArg Complex.im (wedgeTip_width hk L)
  simp only [Complex.sub_im,Complex.conj_im,Complex.mul_I_im,Complex.ofReal_re] at h
  have hp : 0 < (wedgeTip k L).im := by linarith
  cases i
  · exact hp
  · change (conj (wedgeTip k L)).im < 0
    rwa [Complex.conj_im,neg_lt_zero]

theorem AdjacentPair.lower_seam (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (i : Bool) (hs : 0 < s) (hr : 0 < r)
    (hlev : closedRadius k a (pairSector Γ) G (Γ i s) ≤ r) :
    OneLowerSide (lowerLevel (pairSector Γ) (closedRadius k a (pairSector Γ) G) r) (Γ i s) := by
  obtain ⟨F,hf,he,hc⟩ := h.seam_chart hd i hs
  refine OneLowerSide.of_flat (sideHalf_convex i) (sideHalf_open i)
    (bothTips_side h.order h.width.1.1 i) hf.1 hf.2.1 (h.chart_side hs hf) ?_
    (h.radius_closed hd) ⟨(h.edge i s hs).1,hlev⟩ hr
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,hc,self_mem_nhdsWithin] with w hw hw' hu
  rw [hd.radius_inner h.pos hu,hd.radius_eq h.pos hu hw.1 hw.2.1 hw.2.2.2,hw']

end HeunSpectralTrees.Selection
