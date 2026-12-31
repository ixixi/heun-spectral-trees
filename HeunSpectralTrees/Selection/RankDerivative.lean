module

public import HeunSpectralTrees.Selection.RankDecay
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith

/-!
# Differentiating the Cauchy integral off a shortest ray
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric Set Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {γ : ℝ → ℂ}

theorem rayMoment_derivative (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hw : w ∉ range γ) :
    IntegrableOn (fun s ↦ 1/(γ s-w)^2) (Ioi 0) ∧
      HasDerivAt (rayMoment γ) (∫ s in Ioi (0:ℝ), 1/(γ s-w)^2) w := by
  obtain ⟨c,hc,h⟩ := ray_moment_bound hγ hk hd hQ hm hw
  have hdist (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) (z : ℂ) (hz : z ∈ ball w (c/2)) :
      c ≤ ‖γ s-w‖ ∧ ‖γ s-w‖ ≤ 2 * ‖γ s-z‖ := by
    have h' := (h s (le_of_lt hs)).trans (mul_le_of_le_one_right
      (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hs))))
    have hd' := dist_triangle (γ s) z w
    have hz' := mem_ball.mp hz
    simp only [dist_eq_norm] at hd' hz'
    exact ⟨h',by linarith⟩
  have hi := ray_moment_integrable hγ hk hd hQ hm hw
  have hmeas := hγ.2.1.measurable
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z s ↦ 1/(γ s-z)) (F' := fun z s ↦ 1/(γ s-z)^2)
    (bound := fun s ↦ (4/c)*‖1/(γ s-w)‖) (ball_mem_nhds w (half_pos hc))
    (.of_forall fun _ ↦ by apply Measurable.aestronglyMeasurable; fun_prop) hi
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_ (hi.norm.const_mul _) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro z hz
    obtain ⟨h₁,h₂⟩ := hdist s hs z hz
    have hw' := hc.trans_le h₁
    have hz' : 0 < ‖γ s-z‖ := by linarith
    rw [norm_div,norm_pow,norm_one,norm_div,norm_one,div_mul_div_comm,mul_one,
      div_le_div_iff₀ (sq_pos_of_pos hz') (mul_pos hc hw'),one_mul]
    nlinarith [mul_le_mul h₁ le_rfl hw'.le hw'.le, pow_le_pow_left₀ hw'.le h₂ 2]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    intro z hz
    obtain ⟨h₁,h₂⟩ := hdist s hs z hz
    have hn : γ s - z ≠ 0 := norm_pos_iff.mp (by linarith)
    simpa only [one_div,neg_neg] using ((hasDerivAt_id' z).const_sub (γ s)).fun_inv hn

end HeunSpectralTrees.Selection
