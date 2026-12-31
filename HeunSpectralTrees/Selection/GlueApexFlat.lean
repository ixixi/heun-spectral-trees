module

public import HeunSpectralTrees.Selection.GlueApexScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The exponential wedge as a flat image
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t D : ℂ} {Γ : Bool → ℝ → ℂ} {F G : ℂ → ℂ}

theorem ApexChart.flat (h : ApexChart ξ t F G) (hk : 0 < k)
    (hq : (rootPolynomial ξ).eval t ≠ 0) (hd : D^(k+1) = 1) :
    ∀ᶠ w in leftEnd, flatImage k (rootPolynomial ξ) t (wedgeInverse k G D) Complex.exp w := by
  let W := wedgeParameter k D
  have ht := wedgeParameter_limit hk D
  have hg := h.local_right.self_of_nhds.1.continuousAt.tendsto.comp ht
  rw [h.inverse_base] at hg
  filter_upwards [ht.eventually h.local_right,
    hg.eventually ((rootPolynomial ξ).continuous.continuousAt.eventually_ne hq)]
    with w hw hq'
  have hn : W w ≠ 0 := wedgeParameter_nonzero hd w
  have hne : G (W w) ≠ t := fun e ↦ hn (hw.2.1.symm.trans ((congrArg F e).trans h.base))
  have ha : AnalyticAt ℂ W w := analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp'
  have he := hw.1.differentiableAt.hasDerivAt.comp w (wedgeParameter_deriv k D w)
  refine ⟨hw.1.comp ha,analyticAt_id.cexp',hne,hq',?_,?_⟩
  · rw [(Complex.hasDerivAt_exp w).deriv]
    exact Complex.exp_ne_zero _
  rw [show deriv (wedgeInverse k G D) w = _ from he.deriv,(Complex.hasDerivAt_exp w).deriv,
    mul_pow,← mul_assoc]
  have hh := hw.2.2
  simp only [Function.comp_apply] at hq'
  rw [div_mul_eq_mul_div,div_eq_iff hq'] at hh
  change (G (W w)-t) * deriv G (W w)^k * (W w * (stretch k:ℂ))^k =
    (rootPolynomial ξ).eval (G (W w)) * Complex.exp w ^ k
  calc
    _ = ((coneExponent k:ℂ)^k * W w * (rootPolynomial ξ).eval (G (W w))) *
        (W w * (stretch k:ℂ))^k := by rw [show (G (W w)-t) * deriv G (W w)^k = _ from hh]
    _ = (rootPolynomial ξ).eval (G (W w)) * W w ^ (k+1) *
        ((coneExponent k:ℂ) * (stretch k:ℂ))^k := by rw [mul_pow,mul_pow,pow_succ]; ring
    _ = _ := by rw [stretch_dual hk,one_pow,mul_one,show W w ^ (k+1) = _ from wedgeParameter_pow hd w]

theorem exp_to_start : Tendsto Real.exp atBot (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot,.of_forall fun s ↦ Real.exp_pos s⟩

theorem ApexLines.trace (h : ApexLines k F G Γ D) (i : Bool) (y : ℝ)
    (hy : phase (stretch k*y) = phase (edgeHeight (apexGap k) i)) :
    ∀ᶠ s in atBot, wedgeInverse k G D (onLine y s) = Γ i (Real.exp s) := by
  filter_upwards [exp_to_start.eventually (h.2 i)] with s hs
  rw [wedgeInverse,wedgeParameter_line,hy]
  exact hs.2

end HeunSpectralTrees.Selection
