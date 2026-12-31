module

public import HeunSpectralTrees.Selection.ChartPole
public import HeunSpectralTrees.Selection.ChartFubini
public import HeunSpectralTrees.Selection.ZeroMeasures

/-!
# The Cauchy field has positive antiholomorphic derivative in a regular chart
-/

@[expose] public noncomputable section

open MeasureTheory Complex

namespace HeunSpectralTrees.Selection

variable {w : ℂ → ℂ} {U K : Set ℂ} {μ : ProbabilityMeasure ℂ}

def pulledField (μ : ProbabilityMeasure ℂ) (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv w z * cauchy μ (w z)

def pulledPole (w : ℂ → ℂ) (x z : ℂ) : ℂ := deriv w z * (1 / (w z-x))

theorem deriv_sub_pole (x : ℂ) {z : ℂ} (hw : AnalyticAt ℂ w z) :
    deriv (fun y ↦ w y-x) z = deriv w z :=
  (hw.differentiableAt.hasDerivAt.sub_const x).deriv

theorem positive_pole (hw : AnalyticOnNhd ℂ w U)
    (hinj : Set.InjOn w U) (hd : ∀ z ∈ U, deriv w z ≠ 0) (x : ℂ) :
    PositiveBarOn (pulledPole w x) U := by
  intro p hc hp hn hs
  have ht := chart_pole_positive (w := fun z ↦ w z-x)
    (fun z hz ↦ (hw z hz).sub analyticAt_const)
    (fun z hz u hu he ↦ hinj hz hu (sub_left_inj.mp he))
    (fun z hz ↦ by rw [deriv_sub_pole x (hw z hz)]; exact hd z hz)
    p hc hp hn hs
  obtain ⟨b,hb,he⟩ := ht
  refine ⟨b,hb,Eq.trans ?_ he⟩
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  change pulledPole w x z * barTest p z =
    deriv (fun y ↦ w y-x) z * (1/(w z-x)) * barTest p z
  by_cases hz : barTest p z = 0
  · simp [hz]
  rw [deriv_sub_pole x (hw z (hs (barTest_support p hz)))]
  rfl

theorem pulledField_fubini (hm : Measurable w) (hk : IsCompact K)
    (hw : ∀ z ∈ K, AnalyticAt ℂ w z)
    (hinj : Set.InjOn w K) (hd : ∀ z ∈ K, deriv w z ≠ 0)
    (hs : IsCompact (μ : Measure ℂ).support)
    {p : ℂ → ℂ} (hp : Continuous p) (hps : Function.support p ⊆ K) :
    Integrable (fun z ↦ pulledField μ w z * p z) volume ∧
    Integrable (fun x ↦ ∫ z, pulledPole w x z * p z) (μ : Measure ℂ) ∧
    (∫ z, pulledField μ w z * p z) =
      ∫ x, (∫ z, pulledPole w x z * p z) ∂(μ : Measure ℂ) := by
  have hq : ContinuousOn (fun z ↦ deriv w z * p z) K :=
    (show ContinuousOn (deriv w) K from
      fun z hz ↦ (hw z hz).deriv.continuousAt.continuousWithinAt).mul hp.continuousOn
  have hqs : Function.support (fun z ↦ deriv w z * p z) ⊆ K :=
    fun _ hz ↦ hps (right_ne_zero_of_mul hz)
  have h := chart_weight_fubini hm hk hw hinj hd hs
    (by fun_prop) locallyIntegrable_cauchyKernel hq hqs
  simp only [pulledField,pulledPole,cauchy,mul_right_comm (deriv w _) _ (p _)]
  exact h

theorem pulledField_positive (hm : Measurable w)
    (hw : AnalyticOnNhd ℂ w U)
    (hinj : Set.InjOn w U) (hd : ∀ z ∈ U, deriv w z ≠ 0)
    (hs : IsCompact (μ : Measure ℂ).support) :
    PositiveBarOn (pulledField μ w) U := by
  intro p hc hp hn hsub
  obtain ⟨_,hi,he⟩ := pulledField_fubini hm hc.isCompact (fun z hz ↦ hw z (hsub hz))
    (hinj.mono hsub) (fun z hz ↦ hd z (hsub hz)) hs (barTest_continuous hp) (barTest_support p)
  let g := fun x ↦ ∫ z, pulledPole w x z * barTest p z
  have hg (x : ℂ) : (g x).re ≤ 0 ∧ (g x).im = 0 := by
    obtain ⟨b,hb,h⟩ := positive_pole hw hinj hd x p hc hp hn hsub
    change g x = -(b:ℂ) at h
    simp [h,hb]
  have hr := integral_re hi
  have him := integral_im hi
  simp only [RCLike.re_to_complex] at hr
  simp only [RCLike.im_to_complex] at him
  change ∃ b : ℝ, 0 ≤ b ∧ (∫ z, pulledField μ w z * barTest p z) = -(b : ℂ)
  rw [he]
  refine ⟨-(∫ x, g x ∂(μ : Measure ℂ)).re, neg_nonneg.mpr ?_,?_⟩
  · exact hr.symm.trans_le (integral_nonpos fun x ↦ (hg x).1)
  apply Complex.ext
  · simp [g]
  · simp only [neg_im,ofReal_im,neg_zero]
    exact him.symm.trans ((integral_eq_zero_of_ae (ae_of_all _ fun x ↦ (hg x).2)))

end HeunSpectralTrees.Selection
