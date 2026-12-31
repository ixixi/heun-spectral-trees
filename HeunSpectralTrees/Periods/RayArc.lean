module

public import HeunSpectralTrees.Periods.OnRay
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Compact pieces of minimizing paths, with their arclength lifts -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology

variable {k : ℕ} {t : ℂ} {Q : ℂ[X]} {γ : ℝ → ℂ} {r R x : ℝ}

def rayTime (r R x : ℝ) := r + x*(R-r)
def rayArc (γ : ℝ → ℂ) (r R x : ℝ) := γ (rayTime r R x)
def rayLift (γ : ℝ → ℂ) (r R x : ℝ) := (deriv γ (rayTime r R x))⁻¹

theorem rayTime_pos (hr : 0 < r) (hR : r ≤ R) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < rayTime r R x := add_pos_of_pos_of_nonneg hr (mul_nonneg hx.1 (sub_nonneg.mpr hR))

theorem rayArc_derivative (hγ : Geometry.IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hm : ∀ z, Q.rootMultiplicity z < k)
    (hr : 0 < r) (hR : r ≤ R) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (rayArc γ r R) (deriv γ (rayTime r R x) * (↑(R-r:ℝ) : ℂ)) x := by
  have hv := (hγ.differentiableAt hk hd hm (rayTime_pos hr hR hx)).hasDerivAt
  have ht : HasDerivAt (rayTime r R) (R-r) x := by
    exact (((hasDerivAt_id' x).mul_const (R-r)).const_add r).congr_deriv (one_mul _)
  apply (hv.scomp x ht).congr_deriv
  rw [Complex.real_smul,mul_comm]

theorem rayArc_data (hγ : Geometry.IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (hr : 0 < r) (hR : r ≤ R) :
    ContinuousOn (rayArc γ r R) (Icc 0 1) ∧
    ContinuousOn (rayLift γ r R) (Icc 0 1) ∧
    ContinuousOn (deriv (rayArc γ r R)) (Icc 0 1) ∧
    (∀ x ∈ Icc (0:ℝ) 1, rayArc γ r R x - t ≠ 0) ∧
    (∀ x ∈ Icc (0:ℝ) 1, Q.eval (rayArc γ r R x)*rayLift γ r R x ^ k = rayArc γ r R x-t) := by
  have hc : Continuous (rayTime r R) := by unfold rayTime; fun_prop
  have hv : ContinuousOn (fun x => deriv γ (rayTime r R x)) (Icc 0 1) := by
    intro x hx
    exact ((hγ.acceleration hk hd hm (rayTime_pos hr hR hx)).continuousAt.comp
      hc.continuousAt).continuousWithinAt
  have hn (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :=
    hγ.velocity_ne_zero hk hd hQ hm (rayTime_pos hr hR hx)
  refine ⟨(hγ.2.1.comp hc).continuousOn,hv.inv₀ hn,?_,?_,?_⟩
  · apply (hv.mul (continuousOn_const (c := (↑(R-r:ℝ) : ℂ)))).congr
    exact fun x hx => (rayArc_derivative hγ hk hd hm hr hR hx).deriv
  · exact fun x hx => sub_ne_zero.mpr (hγ.regular hk hd hm (rayTime_pos hr hR hx)).1
  · intro x hx
    rw [rayArc,rayLift,← hγ.arclength hk hd hQ hm (rayTime_pos hr hR hx),
      inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (hn x hx)),mul_one]

theorem rayArc_action (hγ : Geometry.IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hr : 0 < r) (hR : r ≤ R) :
    actionGerm k t (rayArc γ r R) (rayLift γ r R) t = (↑(R-r:ℝ) : ℂ) := by
  rw [action_integral]
  have he : omegaDensity (rayArc γ r R)
      (shiftedLift k t t (rayArc γ r R) (rayLift γ r R)) =ᵐ[pathMeasure]
      (fun _ => (↑(R-r:ℝ) : ℂ)) := by
    filter_upwards [show Ioo (0:ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo]
      with x hx
    have hu := Ioo_subset_Icc_self hx
    have hn := hγ.velocity_ne_zero hk hd hQ hm (rayTime_pos hr hR hu)
    rw [omegaDensity,(rayArc_derivative hγ hk hd hm hr hR hu).deriv]
    simp [shiftedLift,shiftFactor,rayLift,inv_mul_cancel_left₀ hn]
  rw [integral_congr_ae he]
  simp [pathMeasure,integral_const,Measure.real,Real.volume_Ioo]

end HeunSpectralTrees.Periods
