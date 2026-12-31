module

public import HeunSpectralTrees.Selection.ChartKernel
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Normalization and concentration of the regularized pole
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Real Set

namespace HeunSpectralTrees.Selection

def poleApprox (z : ℂ) : ℝ := 2/(‖z‖^2+1)^2

theorem poleApprox_mass :
    Integrable poleApprox volume ∧ (∫ z, poleApprox z) = 2*π := by
  let G := fun r : ℝ ↦ -(r^2+1)⁻¹
  let f := fun r : ℝ ↦ 2/(r^2+1)^2
  have hd (r : ℝ) (_ : r ∈ Ici (0:ℝ)) : HasDerivAt G (r * f r) r := by
    have h := ((((hasDerivAt_id' r).pow 2).add_const 1).inv (by change r^2+1 ≠ 0; positivity)).neg
    convert h using 1
    simp [f]
    ring
  have ht : Tendsto G atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ r^2+1) atTop atTop :=
      tendsto_atTop_mono (fun x ↦ by dsimp; nlinarith [sq_nonneg (x-1)]) tendsto_id
    simpa only [G,Function.comp_def,neg_zero] using (tendsto_inv_atTop_zero.comp h).neg
  have hn (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) : 0 ≤ r * f r :=
    mul_nonneg (le_of_lt hr) (div_nonneg (by norm_num) (sq_nonneg _))
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hn ht
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht
  constructor
  · apply (integrable_fun_norm_addHaar (volume : Measure ℂ) (f := f)).mpr
    simpa only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul] using hi
  change (∫ z : ℂ, f ‖z‖) = _
  rw [integral_fun_norm_addHaar,Complex.finrank_real_complex]
  simp only [Nat.reduceSub,pow_one,smul_eq_mul,h]
  simp [G,Measure.real,NNReal.coe_real_pi,two_mul]

theorem poleApprox_scale (x : ℂ) (p : ℂ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ z, (2*δ/(regSquare δ (z-x))^2) * p z) =
      ∫ u, poleApprox u * p (x + √δ • u) := by
  let f := fun z : ℂ ↦ (2*δ/(regSquare δ (z-x))^2) * p z
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun z ↦ f (x+z)) (√δ) (hR := sqrt_nonneg _)
  rw [Complex.finrank_real_complex,Real.sq_sqrt hδ.le,smul_eq_mul,integral_add_left_eq_self] at h
  change (∫ z, f z) = _
  rw [(inv_mul_eq_iff_eq_mul₀ hδ.ne').mp h.symm,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [f,add_sub_cancel_left,regSquare,Complex.normSq_eq_norm_sq,norm_smul,
    Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,Real.sq_sqrt hδ.le,poleApprox]
  rw [show δ*‖u‖^2+δ = δ*(‖u‖^2+1) by ring]
  field_simp

end HeunSpectralTrees.Selection
