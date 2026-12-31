module

public import HeunSpectralTrees.Main.RadialIntegral
public import HeunSpectralTrees.Main.Joint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Regularizing the radial integral and identifying its additive constant -/
@[expose] public noncomputable section
namespace HeunSpectralTrees

open Filter Topology Metric MeasureTheory Bornology Set

variable {k : ℕ}

theorem heightConstant_integrable (hk : 0 < k) :
    IntervalIntegrable (fun x : ℝ => (1-(1-x)^(1/(k:ℝ)))/x) volume 0 1 := by
  have ha : 1/(k:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (by exact_mod_cast hk : (1:ℝ) ≤ k) |>.trans (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Integrable.mono' (integrable_const (1:ℝ)) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hn := sub_nonneg.mpr hx.2
  have hu := sub_le_self (1:ℝ) hx.1.le
  have hp := Real.rpow_le_one hn hu (by positivity : (0:ℝ) ≤ 1/(k:ℝ))
  have hl := Real.self_le_rpow_of_le_one hn hu ha
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hp) hx.1.le),
    div_le_iff₀ hx.1]
  linarith

namespace Operator
variable (A : Operator k)

theorem radialRemainder_integrable :
    ∀ᶠ t in cobounded ℂ, IntervalIntegrable (A.radialRemainder t) volume 0 1 := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr A.pos
  filter_upwards [A.radialTerm_sum] with t ht
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  let F := fun (m : ℕ) (x : ℝ) => ∑ j ∈ Finset.range m, A.radialTerm t j x
  have hc (m : ℕ) : Continuous (F m) :=
    continuous_finsetSum _ fun j _ =>
      (Complex.continuous_ofReal.comp (radialBeta_continuous (a:=(k:ℝ)⁻¹)
        (by positivity) j)).mul continuous_const
  refine Integrable.mono' (integrable_const
    (∑' m : ℕ, ‖PowerSeries.coeff (m+1) A.branchSeries / t^(m+1)‖)) ?_ ?_
  · refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun m => (hc m).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (ht.2 x hx).tendsto_sum_nat
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hs := summable_norm_iff.mpr (ht.2 x hx).summable
    rw [← (ht.2 x hx).tsum_eq]
    exact (norm_tsum_le_tsum_norm hs).trans
      (hs.tsum_le_tsum (fun m => A.radialTerm_bound t m x hx) ht.1)

def radialHeight (t : ℂ) : ℝ :=
  Real.log ‖t‖ - ∫ x in (0:ℝ)..1, ((1-x)^((k:ℝ)⁻¹) * (A.branchValue (x/t)).re - 1)/x

theorem radialHeight_exterior :
    ∀ᶠ t in cobounded ℂ, A.radialHeight t - heightConstant k = exteriorPotential A t := by
  filter_upwards [A.radialRemainder_integrable, A.radialRemainder_integral] with t hi hs
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi
  have hc := heightConstant_integrable A.pos
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hc
  have he (x : ℝ) :
      ((1-x) ^ ((k:ℝ)⁻¹) * (A.branchValue (x/t)).re - 1)/x =
      (A.radialRemainder t x).re - (1 - (1-x)^(1/(k:ℝ)))/x := by
    simp only [radialRemainder, div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re]
    ring
  simp only [radialHeight,exteriorPotential,heightConstant,hs.tsum_eq,he,
    intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  have hir : Integrable (fun x => (A.radialRemainder t x).re)
      (volume.restrict (Ioc 0 1)) := hi.re
  rw [integral_sub hir hc]
  have hr : (∫ x in Ioc (0:ℝ) 1, (A.radialRemainder t x).re) =
      (∫ x in Ioc (0:ℝ) 1, A.radialRemainder t x).re := integral_re hi
  rw [hr]
  ring

end Operator
end HeunSpectralTrees
