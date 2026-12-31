module

public import HeunSpectralTrees.Periods.BarTest
import Mathlib.Tactic.Ring

/-! # Change of holomorphic coordinates in a weak Cauchy derivative -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Complex MeasureTheory Filter Selection Set
open scoped Topology ComplexConjugate

variable {p q : ℂ → ℝ} {w f : ℂ → ℂ} {U : Set ℂ} {μ : ProbabilityMeasure ℂ}

theorem pull_barTest (hU : IsOpen U) (hw : AnalyticOnNhd ℂ w U) (hi : InjOn w U)
    (hμ : IsCompact (μ : Measure ℂ).support)
    (hc : HasCompactSupport q) (hq : ContDiff ℝ 1 q) (hs : tsupport q ⊆ w '' U)
    (hp : tsupport p ⊆ U) (he : EqOn p (q ∘ w) U) :
    (∫ z, pulledField μ w z * barTest p z) =
      -((2*Real.pi*(∫ x, q x ∂(μ : Measure ℂ)) : ℝ) : ℂ) := by
  have h₁ : (∫ x in w '' U, cauchy μ x * barTest q x) =
      ∫ x, cauchy μ x * barTest q x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      mul_eq_zero_of_right _ (by by_contra h; exact hx (hs (barTest_support q h)))
  have h₂ : (∫ z in U, pulledField μ w z * barTest p z) =
      ∫ z, pulledField μ w z * barTest p z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      mul_eq_zero_of_right _ (by by_contra h; exact hz (hp (barTest_support p h)))
  rw [← (cauchy_barTest hμ hc hq).2,← h₁,← h₂,
    integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet
      (fun z hz => ((hw z hz).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) hi]
  apply setIntegral_congr_fun hU.measurableSet
  intro z hz
  have hg : p =ᶠ[𝓝 z] (q ∘ w) := (hU.eventually_mem hz).mono (fun _ h => he h)
  dsimp only
  rw [pulledField,barTest_comp hq (hw z hz) hg,holomorphic_jacobian (hw z hz).differentiableAt,
    abs_sq,real_smul,← normSq_eq_norm_sq,← mul_conj]
  ring

theorem extend_test (hU : IsOpen U) (hw : AnalyticOnNhd ℂ w U)
    (hf : ContinuousOn f (w '' U)) (hi : LeftInvOn f w U)
    (hc : HasCompactSupport q) (hq : ContDiff ℝ 1 q) (hs : tsupport q ⊆ w '' U) :
    ∃ p : ℂ → ℝ, HasCompactSupport p ∧ ContDiff ℝ 1 p ∧ tsupport p ⊆ U ∧ EqOn p (q ∘ w) U := by
  let p : ℂ → ℝ := U.indicator (q ∘ w)
  have hp : EqOn p (q ∘ w) U := fun z hz => indicator_of_mem hz _
  have hK := hc.isCompact.image_of_continuousOn (hf.mono hs)
  have hsub : tsupport p ⊆ f '' tsupport q := by
    apply closure_minimal _ hK.isClosed
    intro z hz
    have hu : z ∈ U := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    refine ⟨w z,subset_tsupport _ ?_,hi hu⟩
    exact fun h => hz ((hp hu).trans h)
  have hpu : tsupport p ⊆ U := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := hsub hz
    obtain ⟨y,hy,rfl⟩ := hs hx
    rwa [hi hy]
  refine ⟨p,hK.of_isClosed_subset (isClosed_tsupport p) hsub,?_,hpu,hp⟩
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ tsupport p
  · have hu := hpu hz
    have h : p =ᶠ[𝓝 z] (q ∘ w) := (hU.eventually_mem hu).mono (fun _ h => hp h)
    exact (hq.contDiffAt.comp z (((hw z hu).contDiffAt (n := 1)).restrict_scalars ℝ)).congr_of_eventuallyEq h
  · have h : p =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [(isClosed_tsupport p).isOpen_compl.mem_nhds hz] with x hx
      by_contra he
      exact hx (subset_tsupport p he)
    exact contDiffAt_const.congr_of_eventuallyEq h

end HeunSpectralTrees.Periods
