module

public import HeunSpectralTrees.Geometry.HighLevel
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A primitive in the inverse coordinate at infinity -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial MeasureTheory Set Filter Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ}

/-- Integrating the regular part of the normalized differential fixes
the additive constant by requiring a zero at the inverse origin. -/
theorem normalized_primitive (k : ℕ) (hQ : Q.Monic) (t : ℂ) :
    ∃ (r : ℝ) (P : ℂ → ℂ), 0 < r ∧ P 0 = 0 ∧
      ∀ x ∈ ball (0:ℂ) r, HasDerivAt P (dslope (endFactor k Q t) 0 x) x := by
  have h0 : Q.reverse.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hQ.leadingCoeff]
  have hne : Q.reverse.eval 0 ≠ 0 := by simp [h0]
  have hn : Differentiable ℂ (fun x : ℂ => 1 - t * x) := by fun_prop
  have hden : Differentiable ℂ (fun x : ℂ => Q.reverse.eval x) := Q.reverse.differentiable
  have hs : (1 - t * 0) / Q.reverse.eval 0 ∈ Complex.slitPlane := by
    simp [h0, Complex.one_mem_slitPlane]
  have he : ∀ᶠ x in 𝓝 (0 : ℂ), DifferentiableAt ℂ (endFactor k Q t) x := by
    have hc := ((hn 0).div (hden 0) hne).continuousAt
    filter_upwards [(hden 0).continuousAt.eventually_ne hne,
      hc.eventually (Complex.isOpen_slitPlane.mem_nhds hs)] with x hx h
    exact ((hn x).div (hden x) hx).cpow_const h
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp he
  have hd : DifferentiableOn ℂ (dslope (endFactor k Q t) 0) (ball 0 r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr
      fun _ hx => (h hx).differentiableWithinAt
  obtain ⟨P,hP₀,hP⟩ := hd.isExactOn_ball.with_val_at 0 0
  exact ⟨r,P,hr,hP₀,hP⟩

theorem regular_part_deriv {t z : ℂ} {P : ℂ → ℂ} (hQ : Q.Monic) (hz : z ≠ 0)
    (hP : HasDerivAt P (dslope (endFactor k Q t) 0 z⁻¹) z⁻¹) :
    HasDerivAt (fun w : ℂ => -P w⁻¹) ((endFactor k Q t z⁻¹ - 1) / z) z := by
  have h := (hP.comp z (hasDerivAt_inv hz)).neg
  rw [dslope_of_ne _ (inv_ne_zero hz), slope_def_field, endFactor_zero k hQ t, sub_zero] at h
  convert! h using 1
  field_simp

theorem correction_deriv {t z : ℂ} {P : ℂ → ℂ} {u : ℝ} (hQ : Q.Monic)
    (hz : z ≠ 0) (hu : 0 < u)
    (hP : HasDerivAt P (dslope (endFactor k Q t) 0 ((u : ℂ) * z)⁻¹) ((u : ℂ)*z)⁻¹) :
    HasDerivAt (fun x : ℝ => (-P ((x : ℂ) * z)⁻¹).re) (heightCorrection k Q t z u) u := by
  have hh := regular_part_deriv hQ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne') hz) hP
  have hc : HasDerivAt (fun x : ℂ => x * z) z (u : ℂ) := by
    simpa using (hasDerivAt_id' (u : ℂ)).mul_const z
  have h := (hh.comp (u : ℂ) hc).real_of_complex
  rw [show (endFactor k Q t ((u : ℂ) * z)⁻¹ - 1) / ((u : ℂ) * z) * z =
      (endFactor k Q t ((u : ℂ) * z)⁻¹ - 1) / (u : ℂ) by
        rw [← div_div, div_mul_cancel₀ _ hz],
    Complex.div_ofReal_re, Complex.sub_re, Complex.one_re] at h
  exact h

/-- The integral normalization and the local holomorphic primitive agree. -/
theorem endHeight_primitive (hd : Q.natDegree = k+1) (hQ : Q.Monic) (t : ℂ) :
    ∃ (R : ℝ) (P : ℂ → ℂ), 0 < R ∧ ∀ z : ℂ, R < ‖z‖ →
      endHeight k Q t z = Real.log ‖z‖ + (-P z⁻¹).re ∧
      HasDerivAt (fun w : ℂ => -P w⁻¹) ((endFactor k Q t z⁻¹ - 1) / z) z := by
  obtain ⟨r,P,hr,h₀,hP⟩ := normalized_primitive k hQ t
  obtain ⟨_,A,_,hA,ha⟩ := endHeight_bound hd hQ t
  refine ⟨max A r⁻¹, P, hA.trans_le (le_max_left _ _),fun z hz => ?_⟩
  obtain ⟨hzA,hzr⟩ := max_lt_iff.mp hz
  have hz₀ := norm_pos_iff.mp (hA.trans hzA)
  have hsmall : z⁻¹ ∈ ball (0:ℂ) r := by
    rw [mem_ball, dist_zero_right, norm_inv]
    exact inv_lt_of_inv_lt₀ hr hzr
  refine ⟨?_,regular_part_deriv hQ hz₀ (hP _ hsmall)⟩
  let F := fun x : ℝ => (-P ((x : ℂ)*z)⁻¹).re
  have hdiff (u : ℝ) (hu : u ∈ Ici (1:ℝ)) :
      HasDerivAt F (heightCorrection k Q t z u) u := by
    have hu' : 0 < u := zero_lt_one.trans_le hu
    apply correction_deriv hQ hz₀ hu' (hP _ _)
    rw [mem_ball, dist_zero_right, norm_inv, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hu']
    exact inv_lt_of_inv_lt₀ hr (hzr.trans_le (le_mul_of_one_le_left (norm_nonneg _) hu))
  have hi : IntegrableOn (heightCorrection k Q t z) (Ioi 1) := by
    refine (ha z hzA).1.congr_fun ?_ measurableSet_Ioi
    intro u hu
    have hu' : 0 < u := zero_lt_one.trans hu
    exact congrArg (fun x : ℂ => (x.re - 1) / u)
      (endFactor_inv hd t (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu'.ne') hz₀))
  have ht : Tendsto (fun x : ℝ => ((x : ℂ)*z)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero,
      zero_mul, mul_inv] using
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero).mul_const z⁻¹)
  have hf : Tendsto F atTop (𝓝 0) := by
    have hc := ((hP 0 (mem_ball_self hr)).continuousAt.tendsto.comp ht).neg
    rw [h₀, neg_zero] at hc
    exact Complex.continuous_re.continuousAt.tendsto.comp hc
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hdiff hi hf
  rw [endHeight_formula hd t hz₀, he]
  simp [F,sub_eq_add_neg]

end HeunSpectralTrees.Geometry
