module

public import HeunSpectralTrees.Periods.WeightedJump
public import HeunSpectralTrees.Periods.LineBranches

/-! # The oriented jump measure on a line, tested on a neighborhood -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Selection Set Metric Complex
open scoped Topology

variable {t b : ℂ} {μ : ProbabilityMeasure ℂ} {r : ℝ} {L R : ℂ → ℂ}

theorem line_jump (hμ : IsCompact (μ : Measure ℂ).support) (hb : b ≠ 0)
    (ha : AnalyticOnNhd ℂ L (ball t r)) (ha' : AnalyticOnNhd ℂ R (ball t r))
    (hL : ∀ z ∈ ball t r, ((z-t)/b).re < 0 → cauchy μ z = L z)
    (hR : ∀ z ∈ ball t r, 0 < ((z-t)/b).re → cauchy μ z = R z)
    {q : ℂ → ℝ} (hc : HasCompactSupport q) (hq : ContDiff ℝ 1 q) (hs : tsupport q ⊆ ball t r) :
    ((2*Real.pi * (∫ x, q x ∂(μ : Measure ℂ)) : ℝ) : ℂ) =
      ∫ y : ℝ, let z := t+(y:ℂ)*I*b;
        b * (R z-L z) * (q z : ℂ) := by
  let w := fun z : ℂ => t+z*b
  let f := fun z : ℂ => (z-t)/b
  let U := w ⁻¹' ball t r
  have hu : IsOpen U := isOpen_ball.preimage (by unfold w; fun_prop)
  have hw : AnalyticOnNhd ℂ w U :=
    fun _ _ => analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hi : LeftInvOn f w U :=
    fun z _ => by simp only [f,w,add_sub_cancel_left,mul_div_cancel_right₀ _ hb]
  have hd (z : ℂ) : deriv w z = b := by
    have h := (((hasDerivAt_id' z).mul_const b).const_add t).deriv
    simpa only [one_mul] using h
  have hs' : tsupport q ⊆ w '' U := by
    intro z hz
    have h : w (f z) = z := by simp [w,f,div_mul_cancel₀ _ hb]
    exact ⟨f z,show w (f z) ∈ ball t r by rw [h]; exact hs hz,h⟩
  obtain ⟨p,hpc,hpd,hp,he⟩ := extend_test hu hw
    (by unfold f; fun_prop : ContinuousOn f (w '' U)) hi hc hq hs'
  have h₁ : AnalyticOnNhd ℂ (fun z => b*L (w z)) U :=
    fun z hz => analyticAt_const.mul ((ha _ hz).comp (hw _ hz))
  have h₂ : AnalyticOnNhd ℂ (fun z => b*R (w z)) U :=
    fun z hz => analyticAt_const.mul ((ha' _ hz).comp (hw _ hz))
  have hl (z : ℂ) (hz : z ∈ U) (h : z.re < 0) : pulledField μ w z = b*L (w z) := by
    rw [pulledField,hd,hL _ hz]
    change (f (w z)).re < 0
    rwa [hi hz]
  have hr (z : ℂ) (hz : z ∈ U) (h : 0 < z.re) : pulledField μ w z = b*R (w z) := by
    rw [pulledField,hd,hR _ hz]
    change 0 < (f (w z)).re
    rwa [hi hz]
  have he' (z : ℂ) : p z = q (w z) := by
    by_cases hz : z ∈ U
    · exact he hz
    have h₁' : p z = 0 := by by_contra h; exact hz (hp (subset_tsupport p h))
    have h₂' : q (w z) = 0 := by by_contra h; exact hz (hs (subset_tsupport q h))
    exact h₁'.trans h₂'.symm
  rw [weighted_jump_test hu hw hi.injOn hμ h₁ h₂ hl hr hc hq hs' hpc hpd hp he]
  apply integral_congr_ae
  filter_upwards with y
  rw [he',← mul_sub]

end HeunSpectralTrees.Periods
