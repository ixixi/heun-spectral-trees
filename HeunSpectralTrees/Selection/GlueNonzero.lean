module

public import HeunSpectralTrees.Selection.GlueLowerInner
public import HeunSpectralTrees.Selection.GlueLowerApex

/-!
# The tip is the unique point of zero developed radius
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z : ℂ}
    {Γ : Bool → ℝ → ℂ} {B G : ℂ → ℂ}

theorem AdjacentPair.connected_sector (h : AdjacentPair ξ t Γ) : IsPreconnected (pairSector Γ) := by
  obtain ⟨l,hl,_⟩ := h.tip
  rw [← h.component hl]
  exact isPreconnected_connectedComponentIn

theorem AdjacentPair.no_holes (h : AdjacentPair ξ t Γ) : NoHoles (pairSector Γ) := by
  obtain ⟨l,hl,_⟩ := h.tip
  rw [← h.component hl]
  exact sector_no_holes h.ray h.injective h.pos (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) h.mult _

theorem AdjacentPair.unique_zero (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (hz : z ∈ pairSector Γ) (he : tipRadius k a G z = 0) : z = a := by
  obtain ⟨hzero,hpos⟩ := hd.radius_zero h.order
  refine unique_zero_of_levels h.open_sector h.connected_sector (h.radius_closed hd)
    (h.radius_proper hd) ?_ hd.tip ((hd.radius_inner h.pos hd.tip).trans hzero) ?_ hz
    ((hd.radius_inner h.pos hz).trans he)
  · intro r hr w hw
    rcases h.border hw.1 with hi|rfl|⟨i,s,hs,rfl⟩
    · exact h.lower_interior hd hi hr hw.2
    · exact h.lower_apex hd hr hw.2
    · exact h.lower_seam hd i hs hr hw.2
  · filter_upwards [hpos,mem_nhdsWithin_of_mem_nhds
      (h.open_sector.mem_nhds hd.tip)] with w hw hw'
    rwa [hd.radius_inner h.pos hw']

theorem AdjacentPair.development_nonzero (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (z : ℂ) (hz : z ∈ pairSector Γ) : G z ≠ 0 := by
  intro he
  have heq : tipRadius k a G z = 0 := by
    have hn : (k:ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast h.pos.ne')
    rw [tipRadius,he,norm_zero,zero_pow h.pos.ne',mul_zero,Real.zero_rpow hn]
  exact hd.tip_nonzero h.pos ((congrArg G (h.unique_zero hd hz heq).symm).trans he)

end HeunSpectralTrees.Selection
