module

public import HeunSpectralTrees.Periods.Radial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Change of coordinate along the lifted band path

The proof compares two paths with the same endpoints using a primitive
on a common disk. The derivative formula also holds at the endpoints.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {r : ℝ} {w : ℂ × ℂ → ℂ} {t z τ : ℂ}

def bandS (k : ℕ) (Q : ℂ[X]) (w : ℂ × ℂ → ℂ) (t τ : ℂ) :=
  τ * rootFactor k Q (w (t,τ))

theorem bandPole.radial (h : bandPole k Q r w t τ) (hk : 0 < k) (ht : t ≠ 0) :
    (1 - bandS k Q w t τ ^ k)/t = w (t,τ) := by
  rw [bandS, mul_pow, rootFactor_pow hk, ← h.2.2.1, mul_div_cancel_left₀ _ ht]

theorem rootFactor_derivative (hk : 0 < k) (h : rootRegion k Q z) :
    (k : ℂ) * rootFactor k Q z ^ (k-1) * deriv (rootFactor k Q) z =
      Q.reverse.derivative.eval z := by
  have hd := ((rootFactor_analytic k h.1).differentiableAt.hasDerivAt.fun_pow k)
  exact hd.unique ((Q.reverse.hasDerivAt z).congr_of_eventuallyEq
    (Eventually.of_forall (rootFactor_pow hk Q)))

theorem onBand.root_derivative (h : onBand k Q r w t) (hτ : ‖τ ^ k‖ < 2) :
    (t + τ ^ k * Q.reverse.derivative.eval (w (t,τ))) * deriv (fun s => w (t,s)) τ =
       -((k : ℂ) * τ ^ (k-1) * Q.reverse.eval (w (t,τ))) := by
  have hf : AnalyticAt ℂ (fun s : ℂ => w (t,s)) τ :=
    (h τ hτ).1.comp (analyticAt_const.prod analyticAt_id)
  have he : ∀ᶠ s : ℂ in 𝓝 τ, t * w (t,s) = 1 - s ^ k * Q.reverse.eval (w (t,s)) := by
    filter_upwards [(continuousAt_id.pow k).norm.eventually (gt_mem_nhds hτ)] with s hs
    exact (h s hs).2.2.1
  have ha := hf.differentiableAt.hasDerivAt
  have h₁ := ha.const_mul t
  have h₂ := (((hasDerivAt_id' τ).fun_pow k).fun_mul
    ((Q.reverse.hasDerivAt _).comp τ ha)).const_sub 1
  have hh := h₁.unique (h₂.congr_of_eventuallyEq he)
  dsimp only [Function.comp_apply] at hh
  linear_combination hh

private theorem radial_algebra {g g' u P P' : ℂ} (hk : 0 < k)
    (he : g ^ k = P) (hg : (k : ℂ) * g ^ (k-1) * g' = P')
    (hw : (t + τ ^ k * P') * u = -((k : ℂ) * τ ^ (k-1) * P)) :
    (g + τ * (g' * u)) * (t + τ ^ k * P') = t * g := by
  have hp : τ ^ (k - 1) * τ = τ ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hg' : g ^ (k - 1) * g = P := by rw [← pow_succ, Nat.sub_add_cancel hk, he]
  linear_combination τ * g' * hw - τ ^ k * g * hg +
    (-k : ℂ) * P * g' * hp + k * τ ^ k * g' * hg'

theorem onBand.primitive {F : ℂ → ℂ} (h : onBand k Q r w t)
    (hk : 0 < k) (ht : t ≠ 0)
    (hF : ∀ s : ℂ, ‖s‖ < 2 → HasDerivAt F (radialDensity k Q t s) s)
    (hτ : ‖τ‖ ≤ 1) (hr : rootRegion k Q (w (t,τ))) :
    HasDerivAt (fun s => F (bandS k Q w t s))
      (t + τ ^ k * Q.reverse.derivative.eval (w (t,τ)))⁻¹ τ := by
  have hτ' : ‖τ ^ k‖ < 2 := by
    rw [norm_pow]
    exact (pow_le_one₀ (norm_nonneg _) hτ).trans_lt (by norm_num)
  have hv := h τ hτ'
  have hf : AnalyticAt ℂ (fun s : ℂ => w (t,s)) τ :=
    hv.1.comp (analyticAt_const.prod analyticAt_id)
  have hh := (rootFactor_analytic k hr.1).differentiableAt.hasDerivAt.comp τ
    hf.differentiableAt.hasDerivAt
  have hb : ‖bandS k Q w t τ‖ < 2 := by
    rw [bandS, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ).trans_lt hr.2
  have hd := (hF _ hb).comp τ ((hasDerivAt_id' τ).fun_mul hh)
  apply hd.congr_deriv
  simp only [radialDensity, hv.radial hk ht, one_mul]
  have hg := hr.nonzero hk
  have hm := hv.2.2.2.1
  have he := radial_algebra hk (rootFactor_pow hk Q _) (rootFactor_derivative hk hr)
    (h.root_derivative hτ')
  field_simp
  simpa only [mul_assoc] using he


theorem onBand.radial_integral (h : onBand k Q r w t)
    (hk : 0 < k) (ht : t ≠ 0) (hQ : Q.Monic)
    (hR : ∀ τ : ℂ, ‖τ ^ k‖ ≤ 1 → rootRegion k Q (w (t,τ)))
    (hd : DifferentiableOn ℂ (radialDensity k Q t) (ball 0 2))
    {F : ℂ → ℂ} (hF : ∀ s : ℂ, ‖s‖ < 2 → HasDerivAt F (radialDensity k Q t s) s) :
    (∫ x in (0 : ℝ)..1, bandResidue k Q w t x) = ∫ x in (0 : ℝ)..1, radialDensity k Q t x := by
  have h₁ : w (t,1) = 0 := ((h 1 (by simp)).zero_iff hQ).mpr (one_pow k)
  have hx (x : ℝ) (h' : x ∈ uIcc (0 : ℝ) 1) : ‖(x : ℂ)‖ ≤ 1 := by
    rw [uIcc_of_le zero_le_one] at h'
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h'.1]
    exact h'.2
  have he : (∫ x in (0 : ℝ)..1, bandResidue k Q w t x) =
      F (bandS k Q w t (1 : ℝ)) - F (bandS k Q w t (0 : ℝ)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => F (bandS k Q w t x)) (fun x h' => ?_)
      (h.residue_continuous.intervalIntegrable_of_Icc zero_le_one)
    exact (h.primitive hk ht hF (hx x h') (hR x
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx x h')))).comp_ofReal
  have hb : MapsTo Complex.ofReal (uIcc (0 : ℝ) 1) (ball (0 : ℂ) 2) := by
    intro x h'
    rw [mem_ball, dist_zero_right]
    exact (hx x h').trans_lt (by norm_num)
  have hi : IntervalIntegrable (fun x : ℝ => radialDensity k Q t x) volume 0 1 :=
    (hd.continuousOn.comp Complex.continuous_ofReal.continuousOn hb).intervalIntegrable
  rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => F x)
    (fun x h' => (hF x ((hx x h').trans_lt (by norm_num))).comp_ofReal) hi]
  simp [bandS, h₁, rootFactor, eval_zero_reverse hQ]

theorem exterior_radial_formula (A : Operator k) (hk : 0 < k) :
    ∀ᶠ t in cobounded ℂ, HasSum (fun m : ℕ => A.moment m / t ^ (m+1))
      (∫ x in (0 : ℝ)..1, radialDensity k (A.Q k) t x) := by
  obtain ⟨v, R, _, h⟩ := exterior_pole_formula A
  filter_upwards [h, eventually_ne_cobounded 0, radialDensity_exact hk A.monic,
    eventually_band_region k A.monic R] with s hs hn he hb
  have hp : onBand k (A.Q k) R v s := hs.1
  obtain ⟨hd, F, hF⟩ := he
  rw [← hp.radial_integral hk hn A.monic (hb v hp) hd hF]
  exact hs.2

end HeunSpectralTrees.Periods
