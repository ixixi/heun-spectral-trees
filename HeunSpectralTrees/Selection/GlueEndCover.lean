module

public import HeunSpectralTrees.Selection.GlueEndEdge
import Mathlib.Tactic.FieldSimp

/-!
# Every sufficiently far point of the sector belongs to the same logarithmic band
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Bornology
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t b z : ℂ} {Γ : Bool → ℝ → ℂ} {P U : ℂ → ℂ}

def unroll (b z : ℂ) :=
  onLine (arcParam (unitDirection b) (unitDirection z)) (Real.log ‖z‖ - Real.log ‖b‖)

theorem unroll_limit (b : ℂ) :
    Tendsto (unroll b) (cobounded ℂ) rightEnd := by
  apply tendsto_comap_iff.mpr
  apply tendsto_atTop.2
  intro r
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop).eventually
    (eventually_ge_atTop (r+Real.log ‖b‖))] with z hz
  rw [Function.comp_apply,unroll,(onLine_parts _ _).1]
  exact le_sub_iff_add_le.mpr hz

theorem unroll_right (hb : b ≠ 0) (hz : z ≠ 0)
    (hn : unitDirection z ≠ unitDirection b) : endParameter b (unroll b z) = z := by
  let θ := arcParam (unitDirection b) (unitDirection z)
  obtain ⟨_,hθ⟩ := arcParam_spec (direction_norm_one hb) (direction_norm_one hz) hn
  have hv : unitDirection z = unitDirection (phase θ*b) := by
    rw [unitDirection_mul,show unitDirection (phase θ) = phase θ by
      rw [unitDirection,phase_one,Complex.ofReal_one,div_one]]
    exact hθ.symm
  have he := direction_recover hz (mul_ne_zero (phase_ne θ) hb) hv
  rw [norm_mul,phase_one,one_mul] at he
  rw [unroll,endParameter_line]
  exact he

theorem AdjacentPair.end_cover (h : AdjacentPair ξ t Γ)
    (hc : CylinderChart k (rootPolynomial ξ) t P U) :
    let b := terminalCoefficient (Γ false)
    let W := fun z ↦ unroll b (exteriorMap P z)
    Tendsto W (cobounded ℂ) rightEnd ∧
      ∀ᶠ z in cobounded ℂ, z ∈ pairSector Γ →
        (W z).im ∈ Ioo 0 (seamWidth Γ) ∧ cylinderInverse U b (W z) = z := by
  have hb := ((h.ray false).terminal_limit h.pos (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) h.mult).1
  refine ⟨(unroll_limit _).comp hc.escape,?_⟩
  filter_upwards [hc.inverse,hc.escape.eventually (h.far hc),
    (tendsto_norm_cobounded_atTop.comp hc.escape).eventually (eventually_gt_atTop (0:ℝ))]
    with z hz h₁ h₂ hs
  have hn := norm_pos_iff.mp h₂
  obtain ⟨he,hp⟩ := h₁.mp (by rwa [hz.2.1])
  have hs' := arcParam_spec (direction_norm_one hb) (direction_norm_one hn) (he false)
  exact ⟨by rw [unroll,(onLine_parts _ _).2]; exact ⟨hs'.1.1,hp⟩,
    by rw [cylinderInverse,unroll_right hb hn (he false),hz.2.1]⟩

end HeunSpectralTrees.Selection
