module

public import HeunSpectralTrees.Selection.GlueRotation

@[expose] public section

/-! # The reciprocal logarithmic derivative of a regular axis at its starting point -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.Finite

variable {X Y : Fin (k+1) → ℂ} {γ δ : Fin (k+1) → ℝ → ℂ}
    {j l : Fin (k+1)}

open HeunSpectralTrees.LowRadial HeunSpectralTrees.LowContact.Motion

variable {d : Cycle γ}

variable {u : ℝ → ℂ} {W : ℂ}

theorem axis_ratio_zero (hf : RegularAxis X u W) (hc : ContinuousOn u unit)
    (hq : (rootPolynomial X).eval 0 ≠ 0) (hW : W ≠ 0) :
    Tendsto (fun t ↦ u t / deriv u t) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have hv := (hc _ (show (0:ℝ) ∈ unit by simp [unit])).tendsto
    rw [hf.start] at hv
    exact hv.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self)))
  have hp : Tendsto (fun t ↦ (u t / deriv u t)^k) (𝓝[>] 0) (𝓝 0) := by
    have ha := (ht.pow (k+1)).div (((rootPolynomial X).continuous.continuousAt.tendsto.comp
      ht).const_mul (W^k)) (mul_ne_zero (pow_ne_zero k hW) hq)
    rw [zero_pow (Nat.succ_ne_zero k),zero_div] at ha
    apply ha.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht'
    dsimp only [Function.comp_apply,Pi.div_apply]
    rw [←hf.identity t ht',div_pow,pow_succ',mul_div_mul_left _ _ (hf.ne_zero ht')]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hp (ε^k) (by positivity)] with t ht'
  rw [dist_zero_right,norm_pow] at ht'
  rw [dist_zero_right]
  exact lt_of_not_ge (fun h ↦ ht'.not_ge (pow_le_pow_left₀ hε.le h _))

end HeunSpectralTrees.Selection
