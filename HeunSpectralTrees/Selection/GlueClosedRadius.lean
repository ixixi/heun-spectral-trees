module

public import HeunSpectralTrees.Selection.GlueRim
public import HeunSpectralTrees.Selection.GlueRadiusBase
public import HeunSpectralTrees.Selection.GlueLower

/-!
# Continuity and properness on the whole closed sector
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z : ℂ}
    {Γ : Bool → ℝ → ℂ} {B G : ℂ → ℂ}

def closedRadius (k : ℕ) (a : ℂ) (U : Set ℂ) (G : ℂ → ℂ) : ℂ → ℝ :=
  extendFrom U (tipRadius k a G)

theorem SectorDevelopment.radius_inner {Q : ℂ[X]} {U : Set ℂ}
    (hd : SectorDevelopment k Q t a U B G) (hk : 0 < k) (hz : z ∈ U) :
    closedRadius k a U G z = tipRadius k a G z :=
  extendFrom_eq (subset_closure hz) (hd.radius_continuous hk hz).continuousWithinAt.tendsto

theorem AdjacentPair.radius_closed (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G) :
    ContinuousOn (closedRadius k a (pairSector Γ) G) (closure (pairSector Γ)) := by
  apply continuousOn_extendFrom (Subset.rfl)
  intro z hz
  rcases h.border hz with hi|rfl|⟨i,s,hs,rfl⟩
  · exact ⟨_,(hd.radius_continuous h.pos hi).continuousWithinAt.tendsto⟩
  · exact ⟨_,h.radius_apex hd⟩
  · exact ⟨_,h.radius_seam hd i hs⟩

theorem AdjacentPair.radius_proper (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G) (r : ℝ) :
    IsCompact (closedLevel (pairSector Γ) (closedRadius k a (pairSector Γ) G) r) := by
  have hc := h.radius_closed hd
  obtain ⟨R,_,hR⟩ := atTop_basis_Ioi.cobounded_of_norm.eventually_iff.mp
    (h.radius_escape hd (r+1))
  apply (isCompact_closedBall (0:ℂ) R).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic)
  rintro z ⟨hz,hr⟩
  rw [mem_closedBall,dist_zero_right]
  by_contra! hlt
  have hlim := ((hc z hz).tendsto.mono_left
    (nhdsWithin_mono z (show pairSector Γ ⊆ closure (pairSector Γ) from subset_closure)))
  have : (𝓝[pairSector Γ] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hbound : r+1 ≤ closedRadius k a (pairSector Γ) G z := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      (continuous_norm.continuousAt.eventually (lt_mem_nhds hlt)).filter_mono
        nhdsWithin_le_nhds] with w hw hw'
    rw [hd.radius_inner h.pos hw]
    exact (hR hw' hw).le
  exact (lt_add_one r).not_ge (hbound.trans hr)

end HeunSpectralTrees.Selection
