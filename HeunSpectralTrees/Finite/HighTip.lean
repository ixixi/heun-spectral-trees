module

public import HeunSpectralTrees.Finite.HighQuadrant
public import HeunSpectralTrees.Finite.HighTipEquation
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-! # The regular conformal parameter at the singular vertex -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology
open scoped Real

noncomputable section

variable {k : ℕ} {r : ℝ}

theorem regular_tip (hk : 2 < k) (hr : 0 < r) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b (tipPoint k) ∧ b (tipPoint k) = 0 ∧
      deriv b (tipPoint k) ≠ 0 ∧ ∀ᶠ z in 𝓝 (tipPoint k), z ∈ enclosed k →
        b z^(k-1) = (U k r z-U k r (tipPoint k))^k := by
  obtain ⟨W,hW,h⟩ := power_extension (by omega : 1 < k) hr
  have ha := hW _ (tip_inside (by omega))
  obtain ⟨b,hb,h₀,hd,he⟩ := tip_coordinate (by omega : 0 < k-1) ha
    (translated_order hk hr ha h)
  exact ⟨b,hb,h₀,hd,he.mono fun z hz hz' => hz.trans (h z hz')⟩

theorem quadLog_tip (k : ℕ) : quadLog k I = tipPoint k := by
  rw [quadLog,log_I,tipPoint,ofReal_div,ofReal_natCast]
  ring

theorem regular_quadrant_tip (hk : 2 < k) (hr : 0 < r) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b I ∧ b I = 0 ∧ deriv b I ≠ 0 ∧
      ∀ᶠ w in 𝓝 I, w ∈ quadrant →
        b w^(k-1) = (quadrantMap k r w-quadrantMap k r I)^k := by
  obtain ⟨b,hb,hz,hb',he⟩ := regular_tip hk hr
  have hi : I ∈ slitPlane := Or.inr (by simp)
  have hq : AnalyticAt ℂ (quadLog k) I :=
    (analyticAt_const.mul (analyticAt_clog hi)).div_const
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hd : HasDerivAt (quadLog k) (2*(1/I)/k) I :=
    (((hasDerivAt_id' _).clog hi).const_mul 2).div_const _
  rw [← quadLog_tip k] at hb hz hb' he
  refine ⟨b ∘ quadLog k,hb.comp hq,hz,?_,?_⟩
  · rw [(hb.differentiableAt.hasDerivAt.comp _ hd).deriv]
    exact mul_ne_zero hb' (div_ne_zero (mul_ne_zero (by norm_num)
      (div_ne_zero one_ne_zero I_ne_zero)) hn)
  exact (hq.continuousAt.eventually he).mono fun w hw hw' =>
    hw (slit_subset k (quadLog_maps (by omega) hw'))

end
end HeunSpectralTrees.Finite.High.Strip
