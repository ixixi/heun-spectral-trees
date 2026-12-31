module

public import HeunSpectralTrees.Periods.OnRay
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The real part of the terminal action in the metric normalization -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set Bornology
open scoped Topology

variable {k : ℕ} {t : ℂ} {Q : ℂ[X]}

theorem inverse_interval (f : ℝ → ℝ) :
    (∫ u in Ioi (1:ℝ), f u) = ∫ x in Ioo (0:ℝ) 1, (x^2)⁻¹ * f x⁻¹ := by
  have he : (fun x : ℝ => x⁻¹) '' Ioo 0 1 = Ioi 1 := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact one_lt_inv₀ hu.1 |>.mpr hu.2
    · intro hx
      exact ⟨x⁻¹,⟨inv_pos.mpr (zero_lt_one.trans hx),inv_lt_one_of_one_lt₀ hx⟩,inv_inv x⟩
  rw [← he,integral_image_eq_integral_abs_deriv_smul (f' := fun x : ℝ => -(x^2)⁻¹)
    measurableSet_Ioo (fun x hx => (hasDerivAt_inv hx.1.ne').hasDerivWithinAt)
    inv_injective.injOn]
  simp only [smul_eq_mul,abs_neg,abs_inv,abs_sq]

theorem terminal_height (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (t : ℂ) :
    ∀ᶠ z in cobounded ℂ,
      (endAction k Q z⁻¹ t).re = -Geometry.endHeight k Q t z := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (end_agree hk hQ t)
  filter_upwards [eventually_ne_cobounded 0,
    tendsto_inv₀_cobounded.eventually (eventually_endRegion k hQ t),
    tendsto_inv₀_cobounded.eventually (ball_mem_nhds (0:ℂ) hr)] with z hz he hs
  change dist z⁻¹ 0 < r at hs
  rw [dist_zero_right] at hs
  have hi : Integrable (endRegular k Q z⁻¹ t) pathMeasure :=
    ((endRegular_continuous hk he (mem_closedBall_self zero_le_one)).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have heq : (∫ x, (endRegular k Q z⁻¹ t x).re ∂pathMeasure) =
      (∫ x, endRegular k Q z⁻¹ t x ∂pathMeasure).re := integral_re hi
  rw [endAction,Complex.add_re,Complex.log_re,norm_inv,Real.log_inv,← heq,
    Geometry.endHeight_formula hd t hz,inverse_interval,neg_sub,sub_eq_add_neg,add_comm]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hf := @hb ((x:ℂ)*z⁻¹) (by
    rw [dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hx.2.le) hs)
  dsimp only
  rw [endRegular_eq hQ (inv_ne_zero hz) _ hx.1,hf,Geometry.heightCorrection,mul_inv,
    Complex.ofReal_inv,inv_inv,Complex.div_ofReal_re,Complex.sub_re,Complex.one_re]
  have hn := hx.1.ne'
  field_simp

end HeunSpectralTrees.Periods
