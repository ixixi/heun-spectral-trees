module

public import HeunSpectralTrees.Geometry.Exterior
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Continuity of the normalized radial integral on the exterior sheet -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial MeasureTheory Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ}

/-- The real part in the radial integrand follows the k-th root. -/
def heightCorrection (k : ℕ) (Q : Polynomial ℂ) (t z : ℂ) (u : ℝ) : ℝ :=
  ((endFactor k Q t ((u : ℂ) * z)⁻¹).re - 1) / u

theorem endHeight_formula (hd : Q.natDegree = k+1) (t : ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    endHeight k Q t z = Real.log ‖z‖ -
      ∫ u in Ioi (1 : ℝ), heightCorrection k Q t z u := by
  unfold endHeight
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu' : 0 < u := zero_lt_one.trans hu
  exact congrArg (fun x : ℂ => (x.re - 1) / u)
    (endFactor_inv hd t (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu'.ne') hz))

theorem endFactor_regular (k : ℕ) (hQ : Q.Monic) (t : ℂ) :
    ∃ r > 0, ∀ x : ℂ, ‖x‖ < r → ContinuousAt (endFactor k Q t) x := by
  have h0 : Q.reverse.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hQ.leadingCoeff]
  have hne : Q.reverse.eval 0 ≠ 0 := by simp [h0]
  have hn : Continuous (fun x : ℂ => 1 - t * x) := by fun_prop
  have hden : Continuous (fun x : ℂ => Q.reverse.eval x) := Q.reverse.continuous
  have hs : (1 - t * 0) / Q.reverse.eval 0 ∈ Complex.slitPlane := by
    simp [h0, Complex.one_mem_slitPlane]
  have he : ∀ᶠ x in 𝓝 (0 : ℂ), ContinuousAt (endFactor k Q t) x := by
    have hc := hn.continuousAt.div hden.continuousAt hne
    filter_upwards [hden.continuousAt.eventually_ne hne,
      hc.eventually (Complex.isOpen_slitPlane.mem_nhds hs)] with x hx h
    exact (hn.continuousAt.div hden.continuousAt hx).cpow continuousAt_const h
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨r,hr,fun x hx => h (by rw [dist_zero_right]; exact hx)⟩

theorem correction_bound {t : ℂ} {C R : ℝ}
    (h : ∀ z : ℂ, R ≤ ‖z‖ → ‖endFactor k Q t z⁻¹ - 1‖ ≤ C / ‖z‖)
    {z : ℂ} (hz : R ≤ ‖z‖) (hz' : 0 < ‖z‖) {u : ℝ} (hu : 1 < u) :
    ‖heightCorrection k Q t z u‖ ≤ C / ‖z‖ * u ^ (-2 : ℝ) := by
  have hu' : 0 < u := zero_lt_one.trans hu
  have he : ‖(u : ℂ) * z‖ = u * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu']
  have hw : R ≤ ‖(u : ℂ) * z‖ := by
    rw [he]
    exact hz.trans (le_mul_of_one_le_left hz'.le hu.le)
  have hb := (Complex.abs_re_le_norm (endFactor k Q t ((u : ℂ)*z)⁻¹ - 1)).trans (h _ hw)
  rw [Complex.sub_re, Complex.one_re, he] at hb
  rw [heightCorrection, Real.norm_eq_abs, abs_div, abs_of_pos hu']
  refine (div_le_div_of_nonneg_right hb hu'.le).trans_eq ?_
  rw [Real.rpow_neg hu'.le, Real.rpow_two]
  field_simp

theorem continuous_endHeight_outside (hd : Q.natDegree = k+1) (hQ : Q.Monic) (t : ℂ) :
    ∃ R > 0, ∀ z : ℂ, R < ‖z‖ → ContinuousAt (endHeight k Q t) z := by
  obtain ⟨C,A,hC,hA,hbound⟩ := endFactor_bound k hQ t
  obtain ⟨r,hr,hreg⟩ := endFactor_regular k hQ t
  let R := max (A+1) r⁻¹
  have hAR : A < R := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hR := hA.trans hAR
  refine ⟨R,hR,fun z hz => ?_⟩
  have hz' := hR.trans hz
  have hne : ∀ᶠ w in 𝓝 z, R < ‖w‖ := continuous_norm.continuousAt.eventually (lt_mem_nhds hz)
  have hlog : ContinuousAt (fun z : ℂ => Real.log ‖z‖) z :=
    continuous_norm.continuousAt.log hz'.ne'
  have hcont : ContinuousAt (fun w => ∫ u in Ioi (1 : ℝ), heightCorrection k Q t w u) z := by
    apply continuousAt_of_dominated (bound := fun u : ℝ => C / R * u ^ (-2 : ℝ))
    · refine Eventually.of_forall fun w => Measurable.aestronglyMeasurable ?_
      have hmeas : Measurable (fun u : ℝ => Q.reverse.eval ((u : ℂ) * w)⁻¹) :=
        Q.reverse.continuous.measurable.comp (by fun_prop)
      unfold heightCorrection endFactor
      fun_prop
    · filter_upwards [hne] with w hw
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hb : ∀ y : ℂ, R ≤ ‖y‖ → ‖endFactor k Q t y⁻¹ - 1‖ ≤ C / ‖y‖ :=
        fun y hy => hbound y (hAR.trans_le hy)
      exact (correction_bound hb hw.le (hR.trans hw) hu).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC.le hR hw.le)
          (Real.rpow_nonneg (zero_le_one.trans (le_of_lt hu)) _))
    · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : 0 < u := zero_lt_one.trans hu
      have hu₀ : (u : ℂ) * z ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hu'.ne') (norm_pos_iff.mp hz')
      have hw : ‖((u : ℂ) * z)⁻¹‖ < r := by
        rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu']
        exact inv_lt_of_inv_lt₀ hr ((le_max_right _ _).trans_lt
          (hz.trans_le (le_mul_of_one_le_left hz'.le (le_of_lt hu))))
      have hw' : ContinuousAt (fun w : ℂ => ((u : ℂ)*w)⁻¹) z :=
        (continuousAt_const.mul continuousAt_id).inv₀ hu₀
      have hh := (hreg _ hw).comp' (f := fun w : ℂ => ((u : ℂ)*w)⁻¹) hw'
      have hh' := Complex.continuous_re.continuousAt.comp' hh
      exact (hh'.sub continuousAt_const).div_const _
  apply (hlog.sub hcont).congr_of_eventuallyEq
  filter_upwards [hne] with w hw
  exact endHeight_formula hd t (norm_pos_iff.mp (hR.trans hw))

end HeunSpectralTrees.Geometry
