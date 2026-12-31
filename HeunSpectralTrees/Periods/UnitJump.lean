module

public import HeunSpectralTrees.Periods.JumpField
import Mathlib.Tactic.Ring

/-! # The density in the normal coordinate of an action difference -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Complex MeasureTheory Filter Selection Set
open scoped Topology

variable {p q : ℂ → ℝ} {w f F : ℂ → ℂ} {U : Set ℂ} {μ : ProbabilityMeasure ℂ}

theorem ae_off_imaginary_axis : ∀ᵐ z : ℂ ∂volume, z.re ≠ 0 := by
  have h : volume (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]
  have h' := volume_preserving_equiv_real_prod.measure_preimage
    (((measurableSet_singleton (0:ℝ)).prod MeasurableSet.univ).nullMeasurableSet)
  apply measure_mono_null _ (h'.trans h)
  exact fun _ hz => ⟨not_not.mp hz,mem_univ _⟩

theorem unit_jump_test (hU : IsOpen U) (hw : AnalyticOnNhd ℂ w U) (hi : InjOn w U)
    (hμ : IsCompact (μ : Measure ℂ).support)
    (hF : AnalyticOnNhd ℂ F U)
    (hL : ∀ z ∈ U, z.re < 0 → pulledField μ w z = F z)
    (hR : ∀ z ∈ U, 0 < z.re → pulledField μ w z = F z + 1)
    (hc : HasCompactSupport q) (hq : ContDiff ℝ 1 q) (hs : tsupport q ⊆ w '' U)
    (hpc : HasCompactSupport p) (hpd : ContDiff ℝ 1 p)
    (hp : tsupport p ⊆ U) (he : EqOn p (q ∘ w) U) :
    2*Real.pi * (∫ x, q x ∂(μ : Measure ℂ)) = ∫ y : ℝ, p (↑y*I) := by
  have h := pull_barTest hU hw hi hμ hc hq hs hp he
  have ha : (fun z => pulledField μ w z * barTest p z) =ᵐ[volume]
      fun z => F z * barTest p z + rightField p z := by
    filter_upwards [ae_off_imaginary_axis] with z hz
    by_cases hu : z ∈ U
    · rcases hz.lt_or_gt with h₁|h₁
      · rw [hL z hu h₁,rightField,indicator_of_notMem (show z ∉ {u : ℂ | 0 < u.re} from not_lt.mpr h₁.le),add_zero]
      · rw [hR z hu h₁,rightField,indicator_of_mem (show z ∈ {u : ℂ | 0 < u.re} from h₁),add_mul,one_mul]
    · have h₀ : barTest p z = 0 := by
        by_contra hm
        exact hu (hp (barTest_support p hm))
      simp [h₀,rightField,indicator]
  obtain ⟨h₁,h₂⟩ := analytic_barTest hpc hpd (fun z hz => hF z (hp hz))
  rw [integral_congr_ae ha,integral_add h₁ (rightField_integrable hpc hpd),h₂,zero_add] at h
  have h' := congrArg Complex.re h
  rw [rightField_re hpc hpd,neg_re,ofReal_re,neg_inj] at h'
  exact h'.symm

theorem unit_jump (hU : IsOpen U) (hw : AnalyticOnNhd ℂ w U)
    (hf : ContinuousOn f (w '' U)) (hi : LeftInvOn f w U)
    (hμ : IsCompact (μ : Measure ℂ).support) (hF : AnalyticOnNhd ℂ F U)
    (hL : ∀ z ∈ U, z.re < 0 → pulledField μ w z = F z)
    (hR : ∀ z ∈ U, 0 < z.re → pulledField μ w z = F z + 1)
    (hc : HasCompactSupport q) (hq : ContDiff ℝ 1 q) (hs : tsupport q ⊆ w '' U) :
    2*Real.pi * (∫ x, q x ∂(μ : Measure ℂ)) =
      ∫ y in {u : ℝ | ↑u*I ∈ U}, q (w (↑y*I)) := by
  obtain ⟨p,hpc,hpd,hp,he⟩ := extend_test hU hw hf hi hc hq hs
  rw [unit_jump_test hU hw hi.injOn hμ hF hL hR hc hq hs hpc hpd hp he,
    ← integral_indicator (show MeasurableSet {u : ℝ | ↑u*I ∈ U} from
      hU.measurableSet.preimage (by fun_prop : Measurable (fun u : ℝ => (u:ℂ)*I)))]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : (y:ℂ)*I ∈ U
  · rw [indicator_of_mem (show y ∈ {u : ℝ | ↑u*I ∈ U} from hy)]
    exact he hy
  rw [indicator_of_notMem (show y ∉ {u : ℝ | ↑u*I ∈ U} from hy)]
  by_contra h
  exact hy (hp (subset_tsupport p h))

end HeunSpectralTrees.Periods
