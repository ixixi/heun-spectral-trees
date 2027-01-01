module

public import HeunSpectralTrees.Spatial.LogShift
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! # A global integral bound for the shift term of one sector -/

namespace HeunSpectralTrees.Spatial

open MeasureTheory Real Filter Topology

noncomputable section

theorem bounded_slope {f g : ℝ → ℝ} {C : ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hn : ∀ t, 0 ≤ g t)
    (hf : ∀ t, 0 ≤ f t ∧ f t ≤ C) :
    Integrable g ∧ (∫ t, g t) ≤ C := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hm : ∀ a b : ℝ, (∫ t in a..b, g t) ≤ C := by
    intro a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (intervalIntegral.intervalIntegrable_deriv_of_nonneg hc.continuousOn
        (fun t _ => hd t) (fun t _ => hn t))]
    linarith [(hf b).2,(hf a).1]
  have h₀ := (tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ => -x) atTop atBot)
  have h₁ := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have hi : Integrable g := by
    refine integrable_of_intervalIntegral_norm_bounded C
      (fun _ => intervalIntegral.integrableOn_deriv_of_nonneg hc.continuousOn
        (fun t _ => hd t) (fun t _ => hn t)) h₀ h₁ ?_
    exact Eventually.of_forall fun x => by simpa only [Real.norm_of_nonneg (hn _), id_eq] using hm (-x) x
  exact ⟨hi,le_of_tendsto (intervalIntegral_tendsto_integral hi h₀ h₁)
    (Eventually.of_forall fun x => hm (-x) x)⟩

theorem loss_point {k a p u w : ℝ}
    (hk : 0 < k) (ha : 0 < a) (ha' : a < 1) (hp : 0 < p) (hu : 0 < u) (hu' : u ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ p*a/u) (hcap : 1/u-1 ≤ -log a/k) :
    w^2*(1-u)/p ≤ lossSlope a*(k*(1-a)*a*p/u)/k^2 := by
  have h := (div_le_iff₀ (sub_pos.mpr ha')).mp (lossSlope_lower ha ha')
  calc
    _ ≤ (p*a/u)^2*(1-u)/p := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hw' 2) (sub_nonneg.mpr hu')) hp.le
    _ = (p*a/u*a)*(1/u-1) := by field_simp
    _ ≤ (p*a/u*a)*(-log a/k) := mul_le_mul_of_nonneg_left hcap (by positivity)
    _ = (p*a/u/k)*(a*(-log a)) := by ring
    _ ≤ (p*a/u/k)*(lossSlope a*(1-a)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

theorem loss_integral {k : ℝ} {a p u w : ℝ → ℝ}
    (hk : 0 < k) (ha : ∀ t, 0 < a t) (ha' : ∀ t, a t < 1)
    (hp : ∀ t, 0 < p t) (hu : ∀ t, 0 < u t) (hu' : ∀ t, u t ≤ 1)
    (hw : ∀ t, 0 ≤ w t) (hw' : ∀ t, w t ≤ p t*a t/u t)
    (hcap : ∀ t, 1/u t-1 ≤ -log (a t)/k)
    (hd : ∀ t, HasDerivAt a (-(k*(1-a t)*a t*p t/u t)) t)
    (hmeas : AEStronglyMeasurable (fun t => (w t)^2*(1-u t)/p t) volume) :
    Integrable (fun t => (w t)^2*(1-u t)/p t) ∧
    (∫ t, (w t)^2*(1-u t)/p t) ≤ (645/1000)/k^2 := by
  let g := fun t => lossSlope (a t)*(k*(1-a t)*a t*p t/u t)/k^2
  let f := fun t => (645/1000-lossPrim (a t))/k^2
  have hg (t : ℝ) : HasDerivAt f (g t) t := by
    convert (((lossPrim_deriv (ha t) (ha' t)).comp t (hd t)).const_sub (645/1000)).div_const
      (k^2) using 1 <;> try rfl
    unfold g
    ring
  have hf (t : ℝ) : 0 ≤ f t ∧ f t ≤ (645/1000)/k^2 := by
    obtain ⟨h,h'⟩ := lossPrim_bounds (ha t) (ha' t).le
    exact ⟨div_nonneg (sub_nonneg.mpr h') (sq_nonneg _),
      div_le_div_of_nonneg_right (sub_le_self _ h) (sq_nonneg _)⟩
  have hm (t : ℝ) : (w t)^2*(1-u t)/p t ≤ g t :=
    loss_point hk (ha t) (ha' t) (hp t) (hu t) (hu' t) (hw t) (hw' t) (hcap t)
  have hn (t : ℝ) := div_nonneg (mul_nonneg (sq_nonneg (w t)) (sub_nonneg.mpr (hu' t))) (hp t).le
  obtain ⟨hi,h⟩ := bounded_slope hg (fun t => (hn t).trans (hm t)) hf
  exact ⟨hi.mono' hmeas (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (hn t)]; exact hm t),
    (integral_mono_of_nonneg (ae_of_all _ hn) hi (ae_of_all _ hm)).trans h⟩

end
end HeunSpectralTrees.Spatial
