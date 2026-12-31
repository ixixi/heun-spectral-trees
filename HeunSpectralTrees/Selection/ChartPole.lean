module

public import HeunSpectralTrees.Selection.ChartLimit
public import HeunSpectralTrees.Selection.ChartSmooth

/-!
# Weak identities for a logarithmic pole in a holomorphic coordinate
-/

@[expose] public noncomputable section

open Filter Topology MeasureTheory Complex

namespace HeunSpectralTrees.Selection

variable {w : ℂ → ℂ} {U : Set ℂ}

theorem barTest_continuous {p : ℂ → ℝ} (hp : ContDiff ℝ 1 p) : Continuous (barTest p) := by
  have hd (v : ℂ) : Continuous (fun z ↦ (fderiv ℝ p z v:ℂ)) :=
    continuous_ofReal.comp ((hp.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  exact (hd _).add (continuous_const.mul (hd _))

theorem barTest_support (p : ℂ → ℝ) : Function.support (barTest p) ⊆ tsupport p := by
  intro z hz
  by_contra h
  apply hz
  simp [barTest,fderiv_of_notMem_tsupport ℝ h]

theorem chart_pole_positive (hw : AnalyticOnNhd ℂ w U)
    (hinj : Set.InjOn w U) (hd : ∀ z ∈ U, deriv w z ≠ 0) :
    PositiveBarOn (fun z ↦ deriv w z * (1 / w z)) U := by
  intro p hc hp hn hs
  let f := fun n ↦ ∫ z, chartField (slopeEps n) w z * barTest p z
  have ht : Tendsto f atTop (𝓝 (∫ z, deriv w z * (1 / w z) * barTest p z)) :=
    chartField_limit hc.isCompact (fun z hz ↦ hw z (hs hz)) (hinj.mono hs)
      (fun z hz ↦ hd z (hs hz)) (barTest_continuous hp) (barTest_support _)
      (ContinuousLinearMap.id ℝ ℂ)
  have hclosed : IsClosed {u : ℂ | u.re ≤ 0 ∧ u.im = 0} :=
    (isClosed_le continuous_re continuous_const).inter (isClosed_eq continuous_im continuous_const)
  have hmem := hclosed.mem_of_tendsto ht (by
    filter_upwards with n
    unfold f
    rw [chartField_test (slopeEps_pos n) hc hp (fun z hz ↦ hw z (hs hz))]
    simp only [neg_re,neg_im,ofReal_re,ofReal_im,neg_zero,neg_nonpos,
      and_true]
    exact integral_nonneg fun z ↦ mul_nonneg (mul_nonneg (normSq_nonneg _)
      (div_nonneg (mul_nonneg (by norm_num) (slopeEps_pos n).le) (sq_nonneg _))) (hn z))
  refine ⟨_ ,neg_nonneg.mpr hmem.1,?_⟩
  apply Complex.ext
  · simp only [barTest,neg_re,ofReal_re,neg_neg]
  · simpa only [barTest,neg_im,ofReal_im,neg_zero] using hmem.2

theorem chart_pole_derivative (hw : AnalyticOnNhd ℂ w U)
    (hinj : Set.InjOn w U) (hd : ∀ z ∈ U, deriv w z ≠ 0) :
    ChartDerivative (fun z ↦ Real.log ‖w z‖) (fun z ↦ deriv w z * (1 / w z)) U := by
  intro v p hc hp hs
  have ht := chartPotential_limit hc.isCompact (fun z hz ↦ hw z (hs hz)) (hinj.mono hs)
    (fun z hz ↦ hd z (hs hz)) ((hp.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := v))) ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ v))
  let L := reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip v)
  have ht' := chartField_limit hc.isCompact (fun z hz ↦ hw z (hs hz)) (hinj.mono hs)
    (fun z hz ↦ hd z (hs hz)) hp.continuous (subset_tsupport p) L
  exact tendsto_nhds_unique ht (ht'.neg.congr fun n ↦
    (chartPotential_test (slopeEps_pos n) hc hp (fun z hz ↦ hw z (hs hz)) v).symm)

end HeunSpectralTrees.Selection
