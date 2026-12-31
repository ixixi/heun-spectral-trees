module

public import HeunSpectralTrees.Geometry.EulerMean
public import HeunSpectralTrees.Geometry.ExteriorSlit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact power and logarithmic primitives at inner infinity -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {B F : ℂ → ℂ} {z : ℂ} {a : ℝ}

def binomialRoot (k : ℕ) (u : ℂ) := (1-u)^((k:ℂ)⁻¹)

theorem binomialRoot_one (k : ℕ) : binomialRoot k 0 = 1 := by simp [binomialRoot]

theorem analytic_binomialRoot (k : ℕ) : AnalyticAt ℂ (binomialRoot k) 0 := by
  have h : 1-(0:ℂ) ∈ Complex.slitPlane := by simp
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(continuous_const.sub continuous_id).continuousAt.eventually
    (Complex.isOpen_slitPlane.mem_nhds h)] with u hu
  exact ((hasDerivAt_id' u).differentiableAt.const_sub 1).cpow_const hu

theorem binomialRoot_deriv (k : ℕ) : deriv (binomialRoot k) 0 = -(k:ℂ)⁻¹ := by
  have h : 1-(0:ℂ) ∈ Complex.slitPlane := by simp
  have h₁ := (((hasDerivAt_id' (0:ℂ)).const_sub 1).cpow_const (c := (k:ℂ)⁻¹) h).deriv
  simpa only [sub_zero,Complex.one_cpow,mul_one,mul_neg_one] using! h₁

theorem inner_power_correction (k : ℕ) (ha : a < 1) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ ∀ᶠ u in 𝓝 (0:ℂ),
      (1-(a:ℂ))*B u + u*deriv B u = - dslope (binomialRoot k) 0 u := by
  obtain ⟨B,hB,h⟩ := euler_positive (sub_pos.mpr ha)
    (analytic_dslope_zero (analytic_binomialRoot k)).neg
  refine ⟨B,hB,?_⟩
  simpa only [Complex.ofReal_sub,Complex.ofReal_one,Pi.neg_apply] using! h

theorem inner_log_correction (k : ℕ) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0 = 0 ∧ ∀ᶠ u in 𝓝 (0:ℂ),
      u*deriv B u = -dslope (binomialRoot k) 0 u - (k:ℂ)⁻¹ := by
  obtain ⟨B,hB,h₀,h⟩ := euler_zero (analytic_dslope_zero (analytic_binomialRoot k)).neg
  refine ⟨B,hB,h₀,?_⟩
  simpa only [Pi.neg_apply,dslope_same,binomialRoot_deriv,neg_neg] using! h

def innerPowerMain (a : ℝ) (B : ℂ → ℂ) (w : ℂ) :=
  w^(a:ℂ)/(a:ℂ) + w^((a:ℂ)-1) * B w⁻¹

def innerLogMain (k : ℕ) (B : ℂ → ℂ) (w : ℂ) :=
  w - (k:ℂ)⁻¹ * Complex.log w + B w⁻¹

theorem innerPowerMain_deriv (ha : 0 < a) (hz : z ∈ Complex.slitPlane)
    (hB : AnalyticAt ℂ B z⁻¹)
    (he : (1-(a:ℂ))*B z⁻¹ + z⁻¹*deriv B z⁻¹ = - dslope (binomialRoot k) 0 z⁻¹) :
    HasDerivAt (innerPowerMain a B) (binomialRoot k z⁻¹ * z^((a:ℂ)-1)) z := by
  have hn := Complex.slitPlane_ne_zero hz
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  have h₁ := (Complex.hasStrictDerivAt_cpow_const (c := (a:ℂ)) hz).hasDerivAt
  have h₂ := (Complex.hasStrictDerivAt_cpow_const (c := (a:ℂ)-1) hz).hasDerivAt
  have h₃ := hB.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).inv hn)
  have h₄ := dslope_zero_mul (binomialRoot k) z⁻¹
  rw [binomialRoot_one,← neg_eq_iff_eq_neg.mpr he] at h₄
  convert! (h₁.div_const (a:ℂ)).add (h₂.mul h₃) using 1
  rw [Complex.cpow_sub ((a:ℂ)-1) 1 hn,Complex.cpow_one,Function.comp_apply,← sub_add_cancel (binomialRoot k z⁻¹) 1,← h₄]
  field_simp
  ring

theorem innerLogMain_deriv (hz : z ∈ Complex.slitPlane)
    (hB : AnalyticAt ℂ B z⁻¹)
    (he : z⁻¹*deriv B z⁻¹ = -dslope (binomialRoot k) 0 z⁻¹ - (k:ℂ)⁻¹) :
    HasDerivAt (innerLogMain k B) (binomialRoot k z⁻¹) z := by
  have hn := Complex.slitPlane_ne_zero hz
  have h₁ := hB.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).inv hn)
  have h₂ := (hasDerivAt_id' z).sub ((Complex.hasDerivAt_log hz).const_mul (k:ℂ)⁻¹)
  have h₃ := dslope_zero_mul (binomialRoot k) z⁻¹
  rw [binomialRoot_one] at h₃
  convert! h₂.add h₁ using 1
  have h₄ : -(1:ℂ)/z^2 = -(z⁻¹*z⁻¹) := by rw [neg_div,one_div,← mul_inv,pow_two]
  rw [h₄]
  linear_combination -h₃ + z⁻¹ * he

end HeunSpectralTrees.Geometry
