module

public import HeunSpectralTrees.Geometry.Terminal
public import HeunSpectralTrees.Geometry.Meeting
import Mathlib.Tactic.Linarith

/-! # Departure at the cylindrical boundary -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ δ : ℝ → ℂ}

theorem IsShortestRay.terminal_norm (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    ‖terminalCoefficient γ‖ = Real.exp (metricHeight k Q t) := by
  obtain ⟨hn,ht,_⟩ := hγ.terminal_limit hk hd hQ hm
  have he := (hγ.relative_end hk hd hQ hm hd hQ t).sub
    (endHeight_difference_log hk hd hQ t (hγ.escape hk hd hQ hm))
  rw [sub_zero] at he
  have hl : Real.log ‖terminalCoefficient γ‖ = metricHeight k Q t := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (ht.norm.log (norm_ne_zero_iff.mpr hn)) he ?_
    filter_upwards [hγ.end_nonzero hk hd hQ hm] with s hs
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Real.log_div (norm_ne_zero_iff.mpr hs) (Real.exp_pos _).ne',Real.log_exp]
    linarith
  rw [← hl,Real.exp_log (norm_pos_iff.mpr hn)]

theorem unitDirection_atTop {f : ℝ → ℂ} {b : ℂ}
    (h : Tendsto (fun s : ℝ => f s / (Real.exp s:ℂ)) atTop (𝓝 b)) (hn : b ≠ 0) :
    Tendsto (fun s => unitDirection (f s)) atTop (𝓝 (unitDirection b)) := by
  have hu := h.div (Complex.continuous_ofReal.continuousAt.tendsto.comp h.norm)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
  exact hu.congr' (Eventually.of_forall fun s => unitDirection_div (f s) (Real.exp_pos s))

theorem IsShortestRay.terminal_directions (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    ‖terminalDirection γ‖ = 1 ∧
    (∀ z : ℂ, Tendsto (fun s => unitDirection (γ s-z)) atTop (𝓝 (terminalDirection γ))) ∧
    Tendsto (fun s => unitDirection (deriv γ s)) atTop (𝓝 (terminalDirection γ)) := by
  obtain ⟨hn,ht,hv⟩ := hγ.terminal_limit hk hd hQ hm
  refine ⟨?_,?_,unitDirection_atTop hv hn⟩
  · rw [terminalDirection,unitDirection,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hn)]
  · intro z
    have he : Tendsto (fun s : ℝ => z / (Real.exp s:ℂ)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp_rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.tendsto_exp_atTop.const_div_atTop _
    have hh := ht.sub he
    rw [sub_zero] at hh
    exact unitDirection_atTop (hh.congr' (Eventually.of_forall fun _ => (sub_div _ _ _).symm)) hn

theorem IsShortestRay.eq_of_terminal (hγ : IsShortestRay k Q t γ)
    (hδ : IsShortestRay k Q t δ) (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (he : terminalDirection γ = terminalDirection δ) : γ = δ := by
  obtain ⟨P,V,hV,h₀,ha,hi,hp⟩ := endMap_local k hQ t
  have h₁ := (hγ.terminal_formula hk hd hQ hm hV h₀ ha hp).2.2
  have h₂ := (hδ.terminal_formula hk hd hQ hm hV h₀ ha hp).2.2
  unfold terminalDirection unitDirection at he
  rw [hγ.terminal_norm hk hd hQ hm,hδ.terminal_norm hk hd hQ hm] at he
  have hh := (div_left_inj' (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')).mp he
  obtain ⟨s,h₃,h₄,h₅,h₆,hs⟩ := (h₁.and (h₂.and (((hγ.inverse_limit hk hd hQ hm).eventually hV).and
    (((hδ.inverse_limit hk hd hQ hm).eventually hV).and (eventually_gt_atTop 0))))).exists
  rw [hh] at h₃
  have hm' := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (h₃.trans h₄.symm)
  exact hγ.eq_of_meeting hδ hk hd hm hs hs (inv_injective (hi h₅ h₆ hm'))

end HeunSpectralTrees.Geometry
