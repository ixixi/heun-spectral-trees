module

public import HeunSpectralTrees.Periods.Winning
public import HeunSpectralTrees.Periods.TipCharts
import Mathlib.Tactic.Ring

/-! # A normal coordinate at any transverse two-branch equality -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Complex MeasureTheory Filter Selection Set Metric
open scoped Topology

variable {μ : ProbabilityMeasure ℂ} {t : ℂ} {c : ℝ} {A B : ℂ → ℂ}

theorem regular_action_chart (ha : AnalyticAt ℂ A t) (hb : AnalyticAt ℂ B t)
    (hn : deriv A t ≠ deriv B t) :
    ∃ w : ℂ → ℂ, w 0 = t ∧ AnalyticAt ℂ w 0 ∧
      (∀ᶠ z in 𝓝 0, actionChart A B t (w z) = z) ∧
      (∀ᶠ x in 𝓝 t, w (actionChart A B t x) = x) := by
  let f := actionChart A B t
  have hf : AnalyticAt ℂ f t := (ha.sub hb).sub analyticAt_const
  have hd : deriv f t ≠ 0 := by
    have he : deriv f t = deriv A t - deriv B t :=
      ((ha.differentiableAt.hasDerivAt.fun_sub hb.differentiableAt.hasDerivAt).sub_const
        (A t-B t)).deriv
    exact he.trans_ne (sub_ne_zero.mpr hn)
  let w := hf.hasStrictDerivAt.localInverse _ _ _ hd
  have hw : AnalyticAt ℂ w (f t) := hf.analyticAt_localInverse hd
  have h₁ : ∀ᶠ z in 𝓝 (f t), f (w z) = z := hf.hasStrictDerivAt.eventually_right_inverse hd
  have h₂ : ∀ᶠ x in 𝓝 t, w (f x) = x := hf.hasStrictDerivAt.eventually_left_inverse hd
  have h₀ := h₂.self_of_nhds
  rw [show f t = 0 by simp [f,actionChart]] at hw h₁ h₀
  exact ⟨w,h₀,hw,h₁,h₂⟩

theorem normal_coordinate (hs : IsCompact (μ : Measure ℂ).support)
    (ht : (A t).re = (B t).re)
    (ha : AnalyticAt ℂ A t) (hb : AnalyticAt ℂ B t)
    (hn : deriv A t ≠ deriv B t)
    (hno : ∀ᶠ x in 𝓝 t, (A x).re ≠ (B x).re → x ∉ (μ : Measure ℂ).support)
    (he : logKernel μ =ᶠ[𝓝 t] fun u => max (-(A u).re) (-(B u).re)-c) :
    ∃ (w : ℂ → ℂ) (r : ℝ), 0 < r ∧ w 0 = t ∧
      AnalyticOnNhd ℂ w (ball 0 r) ∧ LeftInvOn (actionChart A B t) w (ball 0 r) ∧
      w '' ball 0 r ∈ 𝓝 t ∧
      (∀ z ∈ ball 0 r, (deriv A (w z) - deriv B (w z)) * deriv w z = 1) ∧
      ∀ q : ℂ → ℝ, HasCompactSupport q → ContDiff ℝ 1 q → tsupport q ⊆ w '' ball 0 r →
        2*Real.pi * (∫ x, q x ∂(μ : Measure ℂ)) =
          ∫ y in Ioo (-r) r, q (w (↑y*I)) := by
  obtain ⟨w,h₀,hw,h₁,h₂⟩ := regular_action_chart ha hb hn
  have hc : Tendsto w (𝓝 0) (𝓝 t) := h₀ ▸ hw.continuousAt.tendsto
  have hcat : ∀ᶠ z in 𝓝 0, AnalyticAt ℂ w z ∧ actionChart A B t (w z) = z ∧
      AnalyticAt ℂ A (w z) ∧ AnalyticAt ℂ B (w z) ∧
      ((A (w z)).re ≠ (B (w z)).re → w z ∉ (μ : Measure ℂ).support) ∧
      logKernel μ =ᶠ[𝓝 (w z)] (fun u => max (-(A u).re) (-(B u).re)-c) :=
    hw.eventually_analyticAt.and (h₁.and (hc.eventually (ha.eventually_analyticAt.and
      (hb.eventually_analyticAt.and (hno.and (eventually_eventually_nhds.mpr he))))))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hcat
  have hw' : AnalyticOnNhd ℂ w (ball 0 r) := fun _ hz => (h hz).1
  have hi : LeftInvOn (actionChart A B t) w (ball 0 r) := fun _ hz => (h hz).2.1
  refine ⟨w,r,hr,h₀,hw',hi,?_,?_,?_⟩
  · have hf : ContinuousAt (actionChart A B t) t :=
      ((ha.sub hb).sub analyticAt_const).continuousAt
    have hft : Tendsto (actionChart A B t) (𝓝 t) (𝓝 0) := by
      simpa [actionChart] using hf.tendsto
    filter_upwards [h₂,hft.eventually (ball_mem_nhds _ hr)] with x hx hx'
    exact ⟨actionChart A B t x,hx',hx⟩
  · intro z hz
    exact chart_derivative (t := t) (h hz).2.2.1 (h hz).2.2.2.1 (hw' _ hz)
      ((isOpen_ball.eventually_mem hz).mono fun _ hv => hi hv)
  · intro q hq hq' hsub
    have heq : Ioo (-r) r = {u : ℝ | (u:ℂ)*I ∈ ball (0:ℂ) r} := by
      ext y
      simp only [mem_Ioo,mem_ofPred_eq,mem_ball,dist_zero_right,norm_mul,norm_I,mul_one,
        norm_real,Real.norm_eq_abs,abs_lt]
    rw [heq]
    apply branches_jump (c := c) hs ht isOpen_ball hw' hi _ _ _ _ hq hq' hsub
    · rintro _ ⟨z,hz,rfl⟩; exact (h hz).2.2.1
    · rintro _ ⟨z,hz,rfl⟩; exact (h hz).2.2.2.1
    · rintro _ ⟨z,hz,rfl⟩; exact (h hz).2.2.2.2.1
    · rintro _ ⟨z,hz,rfl⟩; exact (h hz).2.2.2.2.2

end HeunSpectralTrees.Periods
