module

public import HeunSpectralTrees.Periods.Regularize
import Mathlib.Tactic.Ring

/-! # The inhomogeneous equation for arbitrary relative paths -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {A : ℂ → ℂ}

theorem RelativeIntegral.equation (h : RelativeIntegral k Q t A)
    (hk : 2 ≤ k) (hQ : Q.Monic) (hd : Q.natDegree = k+1) :
    AnalyticAt ℂ A t ∧ ∃ B, AnalyticAt ℂ B t ∧ ∀ᶠ s in 𝓝 t,
      HasDerivAt B (-A s) s ∧ pfOperator k Q A s = -1/((k:ℂ)-1) := by
  obtain ⟨w,y,u,G,F,C,M,ρ,r,hf,hc,hu,hr,hw,⟨z,Y,hz,h₀,h₁,h₂,h₃,hm⟩,he⟩ := h
  subst w y
  have hk' : 0 < k := by omega
  have hd₀ := hr.2 _ (show u ∈ ball (0:ℂ) r by rwa [mem_ball,dist_zero_right])
  obtain ⟨ha,hb,ht⟩ := hc.germ hf hk
  obtain ⟨ha',hb',ht'⟩ := compact_action k hz.continuous.1 hz.continuous.2 hz.smooth
    (fun x hx => (hz.regular x hx).1)
  obtain ⟨ha'',hb''⟩ := end_analytic hk' hQ hd₀ hu
  have hx : AnalyticAt ℂ (relativeC k Q t u z Y G F) t :=
    (hb.add (analyticAt_const.mul hb')).add hb''
  have hA : A =ᶠ[𝓝 t] relativeC k Q t u z Y G F := by
    filter_upwards [he,hc.period,hm] with s hs h₁ h₂
    rw [hs,h₁,← h₂,relativeC]
  have hh := end_match hk hd hu hd₀ h₂ h₃ (hz.regular 1 (by simp)).1 (hz.regular 1 (by simp)).2
  have hp := relative_pf hk hQ hd hf.pos (lt_min zero_lt_one (half_pos hf.pos))
    (min_le_left _ _) (min_le_right _ _) (ball_subset_closedBall hc.inside) hc.small hu hd₀ h₂
    hz.continuous.1 hz.continuous.2 hz.smooth (fun x h => hz.diff _ (Ioo_subset_Icc_self h))
    (fun x h => (hz.regular x h).1) (fun x h => (hz.regular x h).2) hf.factor hc.power hx
    (by filter_upwards [hc.sheet,hh] with s hs hs'
        exact ⟨by simpa [tipY,tipZ,shiftedLift,shiftFactor,invGap] using hs,hs'⟩)
  refine ⟨hx.congr hA.symm,relativeAction k Q t u z Y G F,(ha.add ha').add ha'',?_⟩
  filter_upwards [ht,ht',ball_mem_nhds t zero_lt_one,hp,hA.eventually_nhds,hz.shift hk]
    with s hs hs' hb hp' hA' hY
  refine ⟨((hs.add hs').add (end_derivative hk' hQ hd₀ hu hb)).congr_deriv ?_,?_⟩
  · rw [(show A =ᶠ[𝓝 s] relativeC k Q t u z Y G F from hA').eq_of_nhds,relativeC,hY.2.2,intervalIntegral.integral_of_le zero_le_one,
      ← restrict_Ioo_eq_restrict_Ioc,pathMeasure]
    ring
  exact (pf_congr k Q hA').trans hp'

end HeunSpectralTrees.Periods
