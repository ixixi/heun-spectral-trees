module

public import HeunSpectralTrees.Geometry.Segment
public import HeunSpectralTrees.Geometry.ConeModel
public import HeunSpectralTrees.Geometry.Chord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The cost of a ray lifted from a cone chart -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open MeasureTheory Polynomial Set
open scoped Interval Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t z w : ℂ} {s : ℝ} {G : ℂ → ℂ}

theorem cone_path_of_deriv (hk : 0 < k) {p v : ℝ → ℂ}
    (hv : ContinuousOn v (Icc 0 1)) (hp : ∀ s ∈ Icc 0 1, HasDerivAt p (v s) s)
    (hcost : ∀ r ∈ Icc 0 1, density k Q t (p r) * ‖v r‖ =
      coneExponent k * s * r ^ (1/(k:ℝ))) :
    s ∈ pathCosts k Q t (p 0) {p 1} := by
  have hi : IntervalIntegrable v volume 0 1 := hv.intervalIntegrable_of_Icc zero_le_one
  have he (s : ℝ) (hs : s ∈ Icc 0 1) : position (p 0) v s = p s := by
    have hsub : [[(0:ℝ),s]] ⊆ Icc 0 1 := by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2
    have hi' : IntervalIntegrable v volume 0 s := (hv.mono hsub).intervalIntegrable
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hp u (hsub hu)) hi'
    rw [position,hh,add_sub_cancel]
  have h : EqOn (speed k Q t (p 0) v)
      (fun r => coneExponent k * s * r ^ (1/(k:ℝ))) [[(0:ℝ),1]] := by
    rw [uIcc_of_le zero_le_one]
    intro r hr
    unfold speed
    rw [he r hr]
    exact hcost r hr
  have hx : -1 < 1/(k:ℝ) := by linarith [show (0:ℝ) < 1/(k:ℝ) by positivity]
  refine ⟨1,v,zero_le_one,hi,mem_singleton_iff.mpr (he 1 (right_mem_Icc.mpr zero_le_one)),
    ((intervalIntegral.intervalIntegrable_rpow' hx).const_mul (coneExponent k * s)).congr
      (h.symm.mono uIoc_subset_uIcc),?_⟩
  change s = ∫ u in (0:ℝ)..1, speed k Q t (p 0) v u
  rw [intervalIntegral.integral_congr h,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hx),Real.one_rpow,Real.zero_rpow (by positivity : 1/(k:ℝ)+1 ≠ 0),
    sub_zero,add_comm (1/(k:ℝ)) 1]
  change s = coneExponent k*s*(1/coneExponent k)
  have hn := (coneExponent_pos k).ne'
  field_simp

theorem cone_weight (hk : 0 < k) (hs : 0 < s) {v : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (he : ((z-t)/Q.eval z) * v^k = (coneExponent k:ℂ)^k * r * (s:ℂ)^k) :
    density k Q t z * ‖v‖ = coneExponent k * s * r ^ (1/(k:ℝ)) := by
  apply (pow_left_inj₀ (mul_nonneg (density_nonneg _ _ _ _) (norm_nonneg _))
    (mul_nonneg (mul_nonneg (coneExponent_pos k).le hs.le) (Real.rpow_nonneg hr _)) hk.ne').mp
  rw [mul_pow,density,one_div,Real.rpow_inv_natCast_pow (norm_nonneg _) hk.ne',
    ← norm_pow,← norm_mul,he,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (coneExponent_pos _),abs_of_nonneg hr,abs_of_pos hs,mul_pow,mul_pow,
    Real.rpow_inv_natCast_pow hr hk.ne']
  ring

theorem cone_inverse_cost (hk : 0 < k) (hs : 0 < s) (hz : z^(k+1) = (s:ℂ)^k)
    (hG : ∀ r : ℝ, r ∈ Icc 0 1 → AnalyticAt ℂ G (r*z) ∧
      ((G (r*z)-t)/(Q.eval (G (r*z)))) * deriv G (r*z)^k = (coneExponent k:ℂ)^k * (r*z)) :
    distanceTo k Q t (G 0) {G z} ≤ s := by
  let p := fun r : ℝ => G (r*z)
  let v := fun r : ℝ => deriv G (r*z) * z
  have hp (r : ℝ) (hr : r ∈ Icc 0 1) : HasDerivAt p (v r) r := by
    have hd : HasDerivAt (fun u : ℂ => u*z) z (r:ℂ) := by
      simpa only [one_mul] using ((hasDerivAt_id' (r:ℂ)).mul_const z)
    exact (((hG r hr).1.differentiableAt.hasDerivAt).comp (r:ℂ) hd).comp_ofReal
  have hv : ContinuousOn v (Icc 0 1) := by
    have hc : Continuous (fun r : ℝ => (r:ℂ)*z) := by fun_prop
    intro r hr
    exact (((hG _ hr).1.deriv.continuousAt.comp'
      (f := fun r : ℝ => (r:ℂ)*z) (hc.continuousAt (x := r))).mul_const _).continuousWithinAt
  have he (r : ℝ) (hr : r ∈ Icc 0 1) : density k Q t (p r) * ‖v r‖ =
      coneExponent k * s * r ^ (1/(k:ℝ)) := by
    apply cone_weight hk hs hr.1
    unfold p v
    rw [mul_pow,← mul_assoc,(hG r hr).2,← hz,pow_succ]
    ring
  have hu := distanceTo_le k Q t (cone_path_of_deriv hk hv hp he)
  simpa [p] using hu

end HeunSpectralTrees.Geometry
