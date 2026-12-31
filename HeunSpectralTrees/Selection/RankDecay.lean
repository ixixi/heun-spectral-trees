module

public import HeunSpectralTrees.Geometry.RelativeEnd
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# An exponential tail for the Cauchy integral of ray arclength
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric Set Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {γ : ℝ → ℂ}

def rayMoment (γ : ℝ → ℂ) (w : ℂ) : ℂ := ∫ s in Ioi (0:ℝ), 1 / (γ s-w)

/-- The normalization of height fixes the first exponential term of every ray. -/
theorem ray_exp_limit (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    Tendsto (fun r ↦ ‖γ r‖ * exp (-r)) atTop (𝓝 (exp (metricHeight k Q t))) := by
  have h := (hγ.relative_end hk hd hQ hm hd hQ t).sub
    (endHeight_difference_log hk hd hQ t (hγ.escape hk hd hQ hm))
  rw [sub_zero] at h
  apply h.rexp.congr'
  filter_upwards [(hγ.escape hk hd hQ hm).eventually (eventually_gt_atTop 0)] with r hr
  rw [show endHeight k Q t (γ r)-r-(endHeight k Q t (γ r)-log ‖γ r‖) =
    log ‖γ r‖ + -r by ring, exp_add,exp_log hr]

theorem ray_moment_bound (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hw : w ∉ range γ) :
    ∃ c > 0, ∀ s ∈ Ici (0:ℝ), c ≤ ‖γ s-w‖ * exp (-s) := by
  let f := fun s ↦ ‖γ s-w‖ * exp (-s)
  have hf : Continuous f := ((hγ.2.1.sub continuous_const).norm).mul
    (continuous_exp.comp continuous_id.neg)
  have hl : Tendsto f atTop (𝓝 (exp (metricHeight k Q t))) := by
    have h := ray_exp_limit hγ hk hd hQ hm
    have ht := tendsto_exp_neg_atTop_nhds_zero.const_mul ‖w‖
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using h.sub ht) (by simpa using h.add ht)
    · intro s
      dsimp only [f]
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_norm_le _ _) (exp_pos _).le
    · intro s
      dsimp only [f]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (exp_pos _).le
  have hb := half_pos (exp_pos (metricHeight k Q t))
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hl.eventually
    (lt_mem_nhds (half_lt_self (exp_pos _))))
  obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := 0) (b := max T 0)).exists_isMinOn
    ⟨0,le_rfl,le_max_right _ _⟩ hf.continuousOn
  have hfa : 0 < f a := mul_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (fun h ↦ hw ⟨a,h⟩))) (exp_pos _)
  refine ⟨_,lt_min hfa hb,fun s hs ↦ ?_⟩
  rcases le_total T s with h|h
  · exact (min_le_right _ _).trans (hT s h).le
  · exact (min_le_left _ _).trans (ha ⟨hs,h.trans (le_max_left _ _)⟩)

theorem ray_moment_integrable (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hw : w ∉ range γ) :
    IntegrableOn (fun s ↦ 1 / (γ s-w)) (Ioi 0) := by
  obtain ⟨c,hc,h⟩ := ray_moment_bound hγ hk hd hQ hm hw
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).div_const c)
    (by apply Measurable.aestronglyMeasurable; have := hγ.2.1.measurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (show γ s ≠ w from fun e ↦ hw ⟨s,e⟩))
  rw [norm_div,norm_one,div_le_div_iff₀ hn hc,one_mul,mul_comm]
  exact h s (le_of_lt hs)

end HeunSpectralTrees.Selection
