module

public import HeunSpectralTrees.Periods.OnRay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Primitive for the final part of the differential period -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set Bornology
open scoped Topology

variable {k : ℕ} {t w : ℂ} {Q : ℂ[X]} {r : ℝ} {P : ℂ → ℂ}

def tailForm (k : ℕ) (Q : ℂ[X]) (t u : ℂ) := endFactor k Q t u / (1-t*u)

theorem tail_primitive (hk : 0 < k) (hQ : Q.Monic) (t : ℂ) :
    ∃ (r : ℝ) (P : ℂ → ℂ), 0 < r ∧ P 0 = 0 ∧
      ∀ u ∈ ball (0:ℂ) r, HasDerivAt P (tailForm k Q t u) u := by
  have hu := endFactor_analytic hk (rootRegion_near_zero k hQ).self_of_nhds
    (by simp [Complex.one_mem_slitPlane] : 1-t*(0:ℂ) ∈ Complex.slitPlane)
  have hd : AnalyticAt ℂ (tailForm k Q t) 0 :=
    hu.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (by simp)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hd.eventually_analyticAt
  have hf : DifferentiableOn ℂ (tailForm k Q t) (ball 0 r) :=
    fun u hu => (h hu).differentiableAt.differentiableWithinAt
  obtain ⟨P,h₀,hP⟩ := hf.isExactOn_ball.with_val_at 0 0
  exact ⟨r,P,hr,h₀,hP⟩

theorem tail_value (hw : w ≠ 0) (hr : ‖w‖ < r)
    (h₀ : P 0 = 0) (hP : ∀ u ∈ ball (0:ℂ) r, HasDerivAt P (tailForm k Q t u) u) :
    endC k Q w t = (k:ℂ)⁻¹ * P w := by
  let p := fun x : ℝ => (x:ℂ)*w
  have hi (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : p x ∈ ball 0 r := by
    rw [uIcc_of_le zero_le_one] at hx
    rw [mem_ball,dist_zero_right,show p x = (x:ℂ)*w from rfl,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hx.2) hr
  have hp : DifferentiableOn ℂ P (ball 0 r) :=
    fun u hu => (hP u hu).differentiableAt.differentiableWithinAt
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x => P (p x)) (deriv P (p x)*w) x := by
    have hc : HasDerivAt p w x := by
      simpa [p] using (hasDerivAt_id' (x:ℂ)).mul_const w |>.comp_ofReal
    exact (hP _ (hi x hx)).differentiableAt.hasDerivAt.comp x hc
  have hint : IntervalIntegrable (fun x => deriv P (p x)*w) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    have hc : Continuous p := by unfold p; fun_prop
    exact ((hp.deriv isOpen_ball).continuousOn.comp hc.continuousOn hi).mul continuousOn_const
  have he : (∫ x in (0:ℝ)..1, deriv P (p x)*w) = P w := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp [p,h₀]
  rw [← he,intervalIntegral.integral_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc,
    endC,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [show Ioo (0:ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo] with x hx
  rw [(hP _ (hi x (mem_uIcc_of_le hx.1.le hx.2.le))).deriv,tailForm,
    neg_mul,end_eta k Q hw t hx.1,endChange]
  dsimp only [p]
  ring

end HeunSpectralTrees.Periods
