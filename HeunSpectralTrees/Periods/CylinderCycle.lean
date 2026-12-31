module

public import HeunSpectralTrees.Periods.CylinderCorners
public import HeunSpectralTrees.Periods.RotatePeriod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The three integrals around a truncated counterclockwise sector -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Geometry MeasureTheory Metric Complex Planar Selection
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {s : ℝ}

def raySheet (γ : ℝ → ℂ) (u : ℝ) := (deriv γ u)⁻¹

def sectorIntegral (k : ℕ) (Q : ℂ[X]) (t : ℂ) (γ δ Z : ℝ → ℂ) (s : ℝ) :=
  (∫ u in (0:ℝ)..s, omegaDensity γ (raySheet γ) u) +
    (∫ u in (0:ℝ)..sectorAngle γ δ, omegaDensity Z (endDifferential k Q t ∘ Z) u) -
      (∫ u in (0:ℝ)..s, omegaDensity δ (raySheet δ) u)

theorem ray_sheet_cover (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hp : 0 < s) :
    Q.eval (γ s) * raySheet γ s ^ k = γ s - t ∧
    omegaDensity γ (raySheet γ) s = 1 := by
  have hv := hγ.velocity_ne_zero hk hd hQ hm hp
  rw [raySheet,← hγ.arclength hk hd hQ hm hp,inv_pow,mul_inv_cancel_right₀ (pow_ne_zero _ hv)]
  exact ⟨rfl,inv_mul_cancel₀ hv⟩

theorem ray_sheet_integral (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hp : 0 < s) :
    (∫ u in (0:ℝ)..s, omegaDensity γ (raySheet γ) u) = (s:ℂ) := by
  have hh : (∫ u in (0:ℝ)..s, omegaDensity γ (raySheet γ) u) =
      ∫ _u in (0:ℝ)..s, (1:ℂ) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hp.le]
    exact Eventually.of_forall fun u hu ↦ (ray_sheet_cover hγ hk hd hQ hm hu.1).2
  simpa [Complex.real_smul] using hh

structure SectorCycle (k : ℕ) (Q : ℂ[X]) (t : ℂ) (γ δ Z : ℝ → ℂ) (s : ℝ) : Prop where
  pos : 0 < s
  proper : sectorAngle γ δ ∈ Ioo 0 (2*π)
  start : Z 0 = γ s
  finish : Z (sectorAngle γ δ) = δ s
  level : ∀ x, Z x ∈ highLevel k Q t (s + metricHeight k Q t)
  sheet₁ : endDifferential k Q t (Z 0) = raySheet γ s
  sheet₂ : endDifferential k Q t (Z (sectorAngle γ δ)) = raySheet δ s
  diff : ∀ x, DifferentiableAt ℝ Z x
  power : ∀ x, endDifferential k Q t (Z x)^k = (Z x-t)/Q.eval (Z x)
  orientation : ∀ x, endDifferential k Q t (Z x) * deriv Z x = I

theorem sector_angle_integral {Z : ℝ → ℂ} (h : SectorCycle k Q t γ δ Z s)
    (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    sectorIntegral k Q t γ δ Z s = (sectorAngle γ δ:ℂ)*I := by
  have hh : omegaDensity Z (endDifferential k Q t ∘ Z) = fun _ ↦ I :=
    funext h.orientation
  rw [sectorIntegral,ray_sheet_integral hγ hk hd hQ hm h.pos,
    ray_sheet_integral hδ hk hd hQ hm h.pos,hh,intervalIntegral.integral_const,
    Complex.real_smul]
  simp

end HeunSpectralTrees.Periods
