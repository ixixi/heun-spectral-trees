module

public import HeunSpectralTrees.Geometry.Metric
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalization at the cylindrical end -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter MeasureTheory Set
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ}

/-- In the inverse coordinate this is the factor multiplying dz/z. -/
def endFactor (k : ℕ) (Q : Polynomial ℂ) (t x : ℂ) : ℂ :=
  ((1 - t*x) / Q.reverse.eval x) ^ (1 / (k : ℂ))

theorem endFactor_zero (k : ℕ) (hQ : Q.Monic) (t : ℂ) :
    endFactor k Q t 0 = 1 := by
  simp [endFactor, ← coeff_zero_eq_eval_zero, coeff_zero_reverse, hQ.leadingCoeff]

theorem endFactor_inv (hd : Q.natDegree = k+1) (t : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (z ^ k * (z - t) / Q.eval z) ^ (1 / (k : ℂ)) = endFactor k Q t z⁻¹ := by
  let _ : Invertible z := invertibleOfNonzero hz
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) z Q
  rw [eval₂_id, eval₂_id, invOf_eq_inv, hd] at h
  rw [endFactor, ← h, mul_comm (Q.reverse.eval _), ← div_div, pow_succ,
    mul_div_mul_left _ _ (pow_ne_zero _ hz), sub_div, div_self hz, div_eq_mul_inv t z]

theorem endFactor_differentiable (k : ℕ) (hQ : Q.Monic) (t : ℂ) :
    DifferentiableAt ℂ (endFactor k Q t) 0 := by
  have h0 : Q.reverse.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hQ.leadingCoeff]
  have hnum : DifferentiableAt ℂ (fun x : ℂ => 1 - t*x) 0 := by fun_prop
  exact (hnum.div Q.reverse.differentiableAt (by simp [h0])).cpow_const
    (by simp [h0, Complex.one_mem_slitPlane])

theorem endFactor_bound (k : ℕ) (hQ : Q.Monic) (t : ℂ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ z : ℂ, R < ‖z‖ →
      ‖endFactor k Q t z⁻¹ - 1‖ ≤ C / ‖z‖ := by
  obtain ⟨C,hC,h⟩ := Asymptotics.isBigO_iff'.mp (endFactor_differentiable k hQ t).isBigO_sub
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨C,r⁻¹,hC,inv_pos.mpr hr,fun z hz => ?_⟩
  have hz' : dist z⁻¹ 0 < r := by
    rw [dist_zero_right, norm_inv]
    exact inv_lt_of_inv_lt₀ hr hz
  simpa [endFactor_zero k hQ t, div_eq_mul_inv] using hb hz'

/-- For large z the radial integral is absolutely convergent, with its
correction to log |z| bounded in modulus by C / |z|. -/
theorem endHeight_bound (hd : Q.natDegree = k+1) (hQ : Q.Monic) (t : ℂ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ z : ℂ, R < ‖z‖ →
      IntegrableOn (fun u : ℝ =>
        let w := (u : ℂ) * z
        (((w ^ k * (w - t) / Q.eval w) ^ (1 / (k : ℂ))).re - 1) / u) (Ioi 1) ∧
      |endHeight k Q t z - Real.log ‖z‖| ≤ C / ‖z‖ := by
  obtain ⟨C,R,hC,hR,hbound⟩ := endFactor_bound k hQ t
  refine ⟨C,R,hC,hR,fun z hz => ?_⟩
  have hz' := hR.trans hz
  let w := fun u : ℝ => (u : ℂ) * z
  let f := fun u : ℝ =>
    ((((w u) ^ k * (w u - t) / Q.eval (w u)) ^ (1 / (k : ℂ))).re - 1) / u
  let g := fun u : ℝ => C / ‖z‖ * u ^ (-2 : ℝ)
  have hfm : Measurable f := by
    have hw : Continuous w := by unfold w; fun_prop
    have hq : Measurable (fun u => Q.eval (w u)) := (Q.continuous.comp hw).measurable
    unfold f
    fun_prop
  have hgi : IntegrableOn g (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
  have hfg : ∀ᵐ u ∂volume.restrict (Ioi (1 : ℝ)), ‖f u‖ ≤ g u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := zero_lt_one.trans hu
    have he : ‖w u‖ = u * ‖z‖ := by
      rw [show w u = (u : ℂ) * z from rfl, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hu']
    have hw : R < ‖w u‖ := by
      rw [he]
      exact hz.trans_le (le_mul_of_one_le_left hz'.le (le_of_lt hu))
    have hn := norm_pos_iff.mp (hR.trans hw)
    have h := (Complex.abs_re_le_norm (endFactor k Q t (w u)⁻¹ - 1)).trans (hbound (w u) hw)
    rw [Complex.sub_re, Complex.one_re, he] at h
    unfold f g
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hu', endFactor_inv hd t hn]
    refine (div_le_div_of_nonneg_right h hu'.le).trans_eq ?_
    rw [Real.rpow_neg hu'.le, Real.rpow_two]
    field_simp
  have hf : IntegrableOn f (Ioi 1) := Integrable.mono' hgi hfm.aestronglyMeasurable hfg
  refine ⟨hf, ?_⟩
  change |Real.log ‖z‖ - (∫ u in Ioi (1 : ℝ), f u) - Real.log ‖z‖| ≤ C / ‖z‖
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hgi hfg).trans_eq ?_
  unfold g
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

end HeunSpectralTrees.Geometry
