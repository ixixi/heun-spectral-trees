module

public import HeunSpectralTrees.Selection.GlueApex
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp

/-!
# Exact radial parametrization at the marked point
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t : ℂ} {γ : ℝ → ℂ}
    {F G : ℂ → ℂ} {a b : ℝ}

theorem ApexChart.direction (h : ApexChart ξ t F G)
    (hγ : IsShortestRay k (rootPolynomial ξ) t γ) (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ha : RadialAngles γ t a b) :
    Tendsto (fun s ↦ unitDirection (F (γ s))) (𝓝[>] 0)
      (𝓝 (unitDirection (deriv F t) * phase a)) := by
  have h₀ : Tendsto γ (𝓝[>] 0) (𝓝[≠] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hγ.tendsto_start,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hγ.regular hk (natDegree_rootPolynomial ξ) hm hs).1
  have he := h.local_left.self_of_nhds.1.differentiableAt.hasDerivAt.tendsto_slope.comp h₀
  obtain ⟨A,_,hp,hl,_⟩ := ha
  have hh := (unitDirection_limit he h.regular).mul
    ((show Continuous phase by unfold phase; fun_prop).continuousAt.tendsto.comp hl)
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn := sub_ne_zero.mpr (hγ.regular hk (natDegree_rootPolynomial ξ) hm hs).1
  change unitDirection (slope F t (γ s)) * phase (A s) = _
  rw [show phase (A s) = unitDirection (γ s-t) from (hp s hs).symm,
    ← unitDirection_mul,slope_def_field,h.base,sub_zero,div_mul_cancel₀ _ hn]

theorem ApexChart.line (h : ApexChart ξ t F G)
    (hγ : IsShortestRay k (rootPolynomial ξ) t γ) (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ha : RadialAngles γ t a b) :
    let D := unitDirection (deriv F t) * phase a
    D^(k+1) = 1 ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      F (γ s) = D * (departureScale k s:ℂ) ∧ G (D * (departureScale k s:ℂ)) = γ s := by
  let D := unitDirection (deriv F t) * phase a
  have hh : ∀ᶠ s in 𝓝[>] (0:ℝ), unitDirection (F (γ s)) ^ (k+1) = 1 := by
    filter_upwards [h.along hγ hk hm,self_mem_nhdsWithin] with s hs hs'
    rw [← unitDirection_pow,hs,← Complex.ofReal_pow]
    have hp := pow_pos (show 0 < s from hs') k
    rw [unitDirection,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      div_self (Complex.ofReal_ne_zero.mpr hp.ne')]
  have he := hh.mp (eventually_one_power (Nat.succ_pos k) (w := 1)
    (h.direction hγ hk hm ha))
  obtain ⟨s,hs,hs'⟩ := (hh.and he).exists
  refine ⟨by rw [← hs']; exact hs,?_⟩
  filter_upwards [he,h.along hγ hk hm,hγ.tendsto_start.eventually h.local_left,
    self_mem_nhdsWithin] with s hd hp hg hs'
  have hn : ‖F (γ s)‖ = departureScale k s := by
    apply (pow_left_inj₀ (norm_nonneg _) (departureScale_pos _ hs').le (Nat.succ_ne_zero k)).mp
    rw [← norm_pow,hp,← departureScale_pow k hs',norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (departureScale_pos k hs')]
  have hm' : F (γ s) = D * (departureScale k s:ℂ) := by
    change F (γ s) = unitDirection (deriv F t) * phase a * _
    rw [← hn,← hd,unitDirection,div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (hn.trans_ne (departureScale_pos _ hs').ne'))]
  exact ⟨hm',by rw [← hm',hg.2.1]⟩

end HeunSpectralTrees.Selection
