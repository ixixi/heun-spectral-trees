module

public import HeunSpectralTrees.Geometry.Regular
import Mathlib.Tactic.FieldSimp

/-! # Inverse coordinates on a regular disk -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t z : ℂ}

/-- The inverse is analytic and injective on a Euclidean disk in the
flat plane. The differential equation keeps its full phase. -/
theorem regular_inverse (hk : 0 < k) (ht : z ≠ t) (hq : Q.eval z ≠ 0) :
    ∃ (r : ℝ) (w : ℂ → ℂ), 0 < r ∧ w 0 = z ∧
      AnalyticOnNhd ℂ w (ball 0 r) ∧ InjOn w (ball 0 r) ∧
      (∀ x ∈ ball 0 r, deriv w x ^ k * (w x-t) = Q.eval (w x)) ∧
      (∀ x ∈ ball 0 r, Q.eval (w x) ≠ 0) ∧ (∀ x ∈ ball 0 r, w x ≠ t) ∧
      ∃ F : ℂ → ℂ, F z = 0 ∧ (∀ x ∈ ball 0 r, F (w x) = x) ∧
        ∀ᶠ y in 𝓝 z, F y ∈ ball 0 r ∧ w (F y) = y ∧
          IsFlatAt (density k Q t) F y ∧ deriv F y ^ k = (y-t) / Q.eval y := by
  obtain ⟨F,hF₀,hF⟩ := regular_coordinate hk ht hq
  have ha : AnalyticAt ℂ F z := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hF.mono fun _ hx => by obtain ⟨_,_,d,hd,_⟩ := hx.1; exact hd.differentiableAt)
  have hn : deriv F z ≠ 0 := by
    obtain ⟨hp,_,d,hd,he⟩ := hF.self_of_nhds.1
    rw [hd.deriv]
    exact norm_pos_iff.mp (hp.trans_eq he.symm)
  let w := ha.hasStrictDerivAt.localInverse F _ z hn
  have hw : AnalyticAt ℂ w (F z) := ha.analyticAt_localInverse hn
  have h₁ : ∀ᶠ x in 𝓝 z, w (F x) = x := ha.hasStrictDerivAt.eventually_left_inverse hn
  have h₂ : ∀ᶠ y in 𝓝 (F z), F (w y) = y := ha.hasStrictDerivAt.eventually_right_inverse hn
  have hw₀ : w 0 = z := hF₀ ▸ h₁.self_of_nhds
  rw [hF₀] at hw h₂
  have hw' : Tendsto w (𝓝 0) (𝓝 z) := by
    have h := hw.continuousAt.tendsto
    rwa [hw₀] at h
  have hs : ∀ᶠ y in 𝓝 (0:ℂ), AnalyticAt ℂ w y ∧ F (w y) = y ∧
      Q.eval (w y) ≠ 0 ∧ w y ≠ t ∧ deriv w y ^ k * (w y-t) = Q.eval (w y) := by
    filter_upwards [hw.eventually_analyticAt,eventually_eventually_nhds.mpr h₂,
      hw'.eventually hF, hw'.eventually (Q.continuous.continuousAt.eventually_ne hq),
      hw'.eventually_ne ht] with y hy hy' hfy hqy hty
    obtain ⟨hp,_,d,hd,he⟩ := hfy.1
    have hd₀ : d ≠ 0 := norm_pos_iff.mp (hp.trans_eq he.symm)
    have hder := HasDerivAt.of_local_left_inverse hy.continuousAt hd hd₀ hy'
    refine ⟨hy,hy'.self_of_nhds,hqy,hty,?_⟩
    rw [hder.deriv,inv_pow,← hd.deriv,hfy.2,inv_div,div_mul_cancel₀ _ (sub_ne_zero.mpr hty)]
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hs
  refine ⟨r,w,hr,hw₀,fun _ hx => (hball _ hx).1,?_,fun _ hx => (hball _ hx).2.2.2.2,
    fun _ hx => (hball _ hx).2.2.1,fun _ hx => (hball _ hx).2.2.2.1,F,hF₀,
    fun _ hx => (hball _ hx).2.1,?_⟩
  · intro x hx y hy he
    exact (hball _ hx).2.1.symm.trans ((congrArg F he).trans (hball _ hy).2.1)
  · have hb := ha.continuousAt.eventually (ball_mem_nhds _ hr)
    rw [hF₀] at hb
    exact hb.and (h₁.and hF)

end HeunSpectralTrees.Geometry
