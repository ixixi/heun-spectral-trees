module

public import HeunSpectralTrees.Geometry.Ratio
public import HeunSpectralTrees.Geometry.RelativeEnd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison with a fixed tail of a minimizing ray -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open MeasureTheory
open scoped Interval

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ} {s r e : ℝ}

theorem IsShortestRay.height_trial (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (u : ℂ)
    (h : ∀ᶠ r in atTop, distanceTo k Q u u {γ r} ≤ e+r) :
    metricHeight k Q t ≤ e + metricHeight k Q u := by
  obtain ⟨L,hL⟩ := (eventually_regularLevel hk hd hQ u).exists
  have hh := hγ.relative_end hk hd hQ hm hd hQ u
  apply le_of_tendsto hh
  filter_upwards [hγ.escape hk hd hQ hm |>.eventually (eventually_ge_atTop (endRadius Q u)),
    eventually_ge_atTop (L+1-metricHeight k Q t),
    hh.eventually (lt_mem_nhds (show metricHeight k Q t - 1 < metricHeight k Q t by linarith)),h]
    with r hr hr' he h'
  have hhigh : L ≤ endHeight k Q u (γ r) := by linarith
  have hl := hL.1.lower hhigh hk hd hm (Or.inl (show u=u from rfl))
    (show γ r ∈ highLevel k Q u (endHeight k Q u (γ r)) from ⟨hr,rfl⟩)
  rw [hL.height hk hd hQ hm]
  unfold levelCost
  linarith

def relativeDensity (k : ℕ) (t u z : ℂ) : ℝ :=
  ‖(z-u)/(z-t)‖ ^ (1/(k:ℝ))

theorem IsShortestRay.relative_speed (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) (u : ℂ) :
    density k Q u (γ s) * ‖deriv γ s‖ = relativeDensity k t u (γ s) := by
  obtain ⟨ha,hb⟩ := hγ.regular hk hd hm hs
  have he : (γ s-u)/Q.eval (γ s) * deriv γ s^k = (γ s-u)/(γ s-t) := by
    rw [← hγ.arclength hk hd hQ hm hs]
    have ht := sub_ne_zero.mpr ha
    have hv := hγ.velocity_ne_zero hk hd hQ hm hs
    field_simp
  rw [relativeDensity,← he,norm_mul,norm_pow,Real.mul_rpow (norm_nonneg _)
    (pow_nonneg (norm_nonneg _) _),one_div,
    Real.pow_rpow_inv_natCast (norm_nonneg _) hk.ne',density,one_div]

theorem trial_path {F : ℝ → ℝ} (hs : s ≤ r)
    (hv : ContinuousOn (deriv γ) (Icc s r))
    (hγ : ∀ x ∈ Icc s r, DifferentiableAt ℝ γ x)
    (hf : ContinuousOn F (Icc s r)) (he : ∀ x ∈ Icc s r, density k Q t (γ x) * ‖deriv γ x‖ = F x) :
    distanceTo k Q t (γ s) {γ r} ≤ ∫ x in s..r, F x := by
  let v := fun x => deriv γ (x+s)
  have hr : 0 ≤ r-s := sub_nonneg.mpr hs
  have hmap : MapsTo (fun x => x+s) (Icc 0 (r-s)) (Icc s r) :=
    fun _ hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have h₁ : ContinuousOn v (Icc 0 (r-s)) :=
    hv.comp (continuous_id.add continuous_const).continuousOn hmap
  have h₂ : ContinuousOn (fun x => F (x+s)) (Icc 0 (r-s)) :=
    hf.comp (continuous_id.add continuous_const).continuousOn hmap
  have hp (x) (hx : x ∈ Icc 0 (r-s)) : position (γ s) v x = γ (x+s) := by
    have hsub : [[(0:ℝ),x]] ⊆ Icc 0 (r-s) := by
      rw [uIcc_of_le hx.1]
      exact Icc_subset_Icc le_rfl hx.2
    have hi : IntervalIntegrable v volume 0 x := (h₁.mono hsub).intervalIntegrable
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => γ (x+s)) (fun y hy =>
        by simpa only [one_smul,Function.comp_def] using!
          (hγ _ (hmap (hsub hy))).hasDerivAt.scomp y ((hasDerivAt_id' y).add_const s)) hi
    rw [position,hh,zero_add,add_sub_cancel]
  have h₃ : EqOn (speed k Q t (γ s) v) (fun x => F (x+s)) [[(0:ℝ),r-s]] := by
    rw [uIcc_of_le hr]
    intro x hx
    unfold speed
    rw [hp x hx]
    exact he _ (hmap hx)
  have hlast := hp _ (right_mem_Icc.mpr hr)
  rw [sub_add_cancel] at hlast
  apply distanceTo_le k Q t
  refine ⟨r-s,v,hr,h₁.intervalIntegrable_of_Icc hr,mem_singleton_iff.mpr hlast,
    (h₂.intervalIntegrable_of_Icc hr).congr (h₃.symm.mono uIoc_subset_uIcc),?_⟩
  change (∫ x in s..r, F x) = ∫ x in 0..(r-s), speed k Q t (γ s) v x
  rw [intervalIntegral.integral_congr h₃,intervalIntegral.integral_comp_add_right,zero_add,
    sub_add_cancel]

end HeunSpectralTrees.Geometry
