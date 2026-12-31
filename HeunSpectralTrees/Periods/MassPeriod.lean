module

public import HeunSpectralTrees.Periods.CylinderCycle
public import HeunSpectralTrees.Periods.RotatePeriod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The sector probability as an action period -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Geometry MeasureTheory Metric Complex Planar Selection
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {s : ℝ}

variable {μ : ProbabilityMeasure ℂ}

theorem sector_cycles (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hne : γ ≠ δ) (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    ∀ᶠ s in atTop, ∃ Z, SectorCycle k Q t γ δ Z s := by
  obtain ⟨P,G,r,ρ,hr,hρ,h⟩ := cylinder_patch hd hQ t
  filter_upwards [cross_end_corners h hr hρ hγ hδ hne hk hd hQ hm,
    hγ.end_velocity hk hd hQ hm,hδ.end_velocity hk hd hQ hm,
    eventually_gt_atTop (0:ℝ)] with s hs hg hf hp
  obtain ⟨w,hw,hn,h₁,h₂,h₃⟩ := hs
  have hf' := angular_arc h hQ hw hn
  refine ⟨crossEnd G w,hp,(sectorAngle_info hγ hδ hne hk hd hQ hm).1,h₁,h₂,h₃,
    ?_,?_,fun x ↦ (hf' x).2.2.1,fun x ↦ endDifferential_pow hk hd t (hf' x).1,
    fun x ↦ (hf' x).2.2.2⟩
  · rw [h₁,raySheet,hg.1.deriv,inv_inv]
  · rw [h₂,raySheet,hf.1.deriv,inv_inv]

theorem mass_period (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hne : γ ≠ δ) (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    (μ : Measure ℂ) (frontier (openSector γ δ)) = 0 ∧
      sectorFraction γ δ μ = sectorAngle γ δ / (2*π) ∧
      ∀ᶠ s in atTop, (∃ Z, SectorCycle k Q t γ δ Z s) ∧
        ∀ Z, SectorCycle k Q t γ δ Z s →
          (sectorFraction γ δ μ : ℂ) = sectorIntegral k Q t γ δ Z s / (2*π*I) := by
  have h : sectorFraction γ δ μ = sectorAngle γ δ / (2*π) :=
    auxiliary_sector_mass hγ hδ hne hk hd hQ hm ht hs he
  refine ⟨auxiliary_frontier_null hγ hδ hk hd hQ hm hs he,h,?_⟩
  filter_upwards [sector_cycles hγ hδ hne hk hd hQ hm] with s hx
  refine ⟨hx,fun Z hZ ↦ ?_⟩
  rw [h,sector_angle_integral hZ hγ hδ hk hd hQ hm,ofReal_div,ofReal_mul,
    ofReal_ofNat,mul_div_mul_right _ _ I_ne_zero]

end HeunSpectralTrees.Periods
