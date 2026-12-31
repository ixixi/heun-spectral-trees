module

public import HeunSpectralTrees.Selection.ChartEnvelope
public import HeunSpectralTrees.Selection.ChartWeakGradient
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The auxiliary Cauchy equation in an inverse flat coordinate
-/

@[expose] public noncomputable section

open MeasureTheory Polynomial Complex

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {μ : ProbabilityMeasure ℂ}
    {w : ℂ → ℂ} {U V : Set ℂ}

theorem pulledField_measurable (μ : ProbabilityMeasure ℂ) (hm : Measurable w) :
    Measurable (pulledField μ w) :=
  (measurable_deriv w).mul ((measurable_average μ
    (f := fun z : ℂ ↦ 1 / z) (by fun_prop)).comp hm)

theorem pulledField_pow (ho : IsOpen U) (hm : Measurable w)
    (hw : AnalyticOnNhd ℂ w U) (hinj : Set.InjOn w U)
    (hd : ∀ z ∈ U, deriv w z ≠ 0)
    (hq : ∀ z ∈ U, Q.eval (w z) ≠ 0)
    (hflat : ∀ z ∈ U, deriv w z ^ k * (w z - t) = Q.eval (w z))
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    ∀ᵐ z ∂volume, z ∈ U → pulledField μ w z ^ k = 1 := by
  have ha := ae_chart_pullback hm ho.measurableSet hw hinj hd he
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mp ha] with z hz hz'
  rw [pulledField,mul_pow,hz hz',← mul_div_assoc,hflat z hz',div_self (hq z hz')]

theorem auxiliary_envelope_compact (hk : 0 < k) (hm : Measurable w)
    (hw : AnalyticOnNhd ℂ w U) (hinj : Set.InjOn w U)
    (hd : ∀ z ∈ U, deriv w z ≠ 0)
    (hq : ∀ z ∈ U, Q.eval (w z) ≠ 0)
    (hflat : ∀ z ∈ U, deriv w z ^ k * (w z - t) = Q.eval (w z))
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z)
    (ho : IsOpen V) (hc : Convex ℝ V) (hv : IsCompact (closure V))
    (hsub : closure V ⊆ U) :
    ∃ (W : ℂ → ℝ) (B : Set ℂ) (c : ℂ → ℝ), LipschitzWith 1 W ∧
      (∀ᵐ z ∂volume, z ∈ V → logKernel μ (w z) = W z) ∧
      B ⊆ {a | a ^ k = 1} ∧ B.Finite ∧
      ∀ z ∈ V, IsGreatest ((fun a ↦ c a + (z*a).re) '' B) (W z) := by
  have hVU : V ⊆ U := subset_closure.trans hsub
  have hfin : Set.Finite {a : ℂ | a ^ k = 1} := by
    classical
    exact (nthRootsFinset k (1 : ℂ)).finite_toSet.subset
      (fun _ hz ↦ (mem_nthRootsFinset hk _).mpr hz)
  have hI := chart_translated_integrable hm hv (fun z hz ↦ hw z (hsub hz))
    (hinj.mono hsub) (fun z hz ↦ hd z (hsub hz)) hs (by fun_prop) locallyIntegrable_logKernel
  exact weak_flat_envelope ho hc (pulledField_measurable μ hm) hfin
    (fun _ ha ↦ norm_eq_one_of_pow_eq_one ha hk.ne')
    (pulledField_pow ho hm (hw.mono hVU) (hinj.mono hVU) (fun z hz ↦ hd z (hVU hz))
      (fun z hz ↦ hq z (hVU hz)) (fun z hz ↦ hflat z (hVU hz)) he)
    (pulledField_positive hm (hw.mono hVU) (hinj.mono hVU) (fun z hz ↦ hd z (hVU hz)) hs)
    (IntegrableOn.mono_set hI.integral_prod_left subset_closure)
    (chartDerivative_pulledField hm (hw.mono hVU) (hinj.mono hVU)
      (fun z hz ↦ hd z (hVU hz)) hs)

end HeunSpectralTrees.Selection
