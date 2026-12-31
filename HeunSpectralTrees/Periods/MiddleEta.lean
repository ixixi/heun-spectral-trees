module

public import HeunSpectralTrees.Periods.RayArc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The differential period on the compact part of a shortest ray -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set Bornology
open scoped Topology

variable {k : ℕ} {t : ℂ} {Q : ℂ[X]} {γ : ℝ → ℂ} {r R : ℝ}

theorem middle_eta (hγ : Geometry.IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hr : 0 < r) (hR : r ≤ R) :
    etaGerm k t (rayArc γ r R) (rayLift γ r R) t =
      ∫ s in r..R, 1/(γ s-t) := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (fun s => 1/(γ s-t)) (R-r) r
  rw [mul_zero,add_zero,mul_one,add_sub_cancel] at h
  rw [← h,intervalIntegral.integral_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc,
    ← integral_smul]
  unfold etaGerm transportIntegral
  apply integral_congr_ae
  filter_upwards [show Ioo (0:ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo]
    with x hx
  have hu := Ioo_subset_Icc_self hx
  have hn := hγ.velocity_ne_zero hk hd hQ hm (rayTime_pos hr hR hu)
  simp only [transportTerm,transportFactor,rising_zero,pow_zero,one_mul,sub_self,
    zero_mul,sub_zero,Complex.one_cpow,pathDensity,Complex.real_smul]
  rw [(rayArc_derivative hγ hk hd hm hr hR hu).deriv,rayLift,rayArc,
    mul_comm (R-r) x]
  change (deriv γ (rayTime r R x))⁻¹ / (γ (rayTime r R x)-t) *
      (deriv γ (rayTime r R x)*↑(R-r:ℝ)) = ↑(R-r:ℝ) * (1/(γ (rayTime r R x)-t))
  field_simp

end HeunSpectralTrees.Periods
