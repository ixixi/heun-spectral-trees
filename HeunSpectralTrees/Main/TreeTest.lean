module

public import HeunSpectralTrees.Periods.BarTest
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Testing a local primitive of the Cauchy kernel near a compact set -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Selection Periods Set Filter MeasureTheory Complex
open scoped Topology Real
variable {p : ℂ → ℝ} {F φ : ℂ → ℂ}

theorem barTest_smooth (hp : ContDiff ℝ 2 p) : ContDiff ℝ 1 (barTest p) := by
  have hd := hp.fderiv_right (m := 1) (by norm_num)
  have hc (v : ℂ) := ofRealCLM.contDiff.comp (hd.clm_apply (contDiff_const (c := v)))
  exact (hc 1).add (contDiff_const.mul (hc I))

theorem barTest_derivative (hp : ContDiff ℝ 2 p) (v z : ℂ) :
    fderiv ℝ (barTest p) z v = barTest (fun w ↦ fderiv ℝ p w v) z := by
  have hd := (hp.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  have h (w : ℂ) := ofRealCLM.hasFDerivAt.comp z
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w z))
  have he : HasFDerivAt (barTest p) _ z := (h 1).add ((h I).const_mul I)
  rw [he.fderiv, barTest, fderiv_clm_apply hd (differentiableAt_const v)]
  have hs := hp.contDiffAt (x := z) |>.isSymmSndFDerivAt (by simp)
  simp [hs.eq v 1, hs.eq v I]

theorem derivative_test (v : ℂ) (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ)
    (hF : ∀ z ∈ tsupport φ, AnalyticAt ℂ F z) :
    (∫ z, F z * fderiv ℝ φ z v) = -∫ z, fderiv ℝ F z v * φ z := by
  have hFC : ContinuousOn F (tsupport φ) :=
    fun z hz ↦ (hF z hz).continuousAt.continuousWithinAt
  have hd (z : ℂ) (hz : z ∈ tsupport φ) :=
    ((hF z hz).contDiffAt (n := 1)).restrict_scalars ℝ
  have hFC' : ContinuousOn (fun z ↦ fderiv ℝ F z v) (tsupport φ) :=
    fun z hz ↦ (((hd z hz).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have hpC' : Continuous (fun z ↦ fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (test_product_integrable hc hFC' hφ.continuous.continuousOn (subset_tsupport φ))
    (test_product_integrable hc hFC hpC'.continuousOn
      ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ v)))
    (test_product_integrable hc hFC hφ.continuous.continuousOn (subset_tsupport φ))
    (fun z hz ↦ (hd z hz).differentiableAt one_ne_zero)
    (fun z _ ↦ hφ.differentiable one_ne_zero z)

theorem tsupport_barTest (p : ℂ → ℝ) :
    tsupport (barTest p) ⊆ tsupport (fderiv ℝ p) := by
  apply closure_mono
  intro z hz
  change barTest p z ≠ 0 at hz
  intro h
  change fderiv ℝ p z = 0 at h
  simp [barTest, h] at hz

theorem test_annihilated (hc : HasCompactSupport p) (hp : ContDiff ℝ 2 p)
    (hF : ∀ z ∈ tsupport (fderiv ℝ p), AnalyticAt ℂ F z) :
    (∫ z, deriv F z * barTest p z) = 0 := by
  have ha : HasCompactSupport (barTest p) :=
    (hc.fderiv ℝ).isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_barTest _)
  have hd := derivative_test 1 ha (barTest_smooth hp)
    (fun z hz ↦ hF z (tsupport_barTest _ hz))
  simp only [barTest_derivative hp] at hd
  have hh (z : ℂ) (hz : z ∈ tsupport (fun x ↦ fderiv ℝ p x 1)) : AnalyticAt ℂ F z := by
    apply hF
    refine closure_mono (s := Function.support (fun x ↦ fderiv ℝ p x 1)) ?_ hz
    intro x h
    exact fun e ↦ h (by dsimp only; rw [show fderiv ℝ p x = 0 from e]; rfl)
  rw [(analytic_barTest (hc.fderiv_apply ℝ 1)
    ((hp.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const) hh).2,
    eq_neg_iff_add_eq_zero, zero_add] at hd
  rw [← hd]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : barTest p z = 0
  · simp [hz]
  have h := hF z (tsupport_barTest _ (subset_tsupport _ hz))
  rw [(h.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp

theorem primitive_obstruction {x : ℂ} (hc : HasCompactSupport p) (hp : ContDiff ℝ 2 p)
    (hx : p x = 1) (hF : ∀ z ∈ tsupport (fderiv ℝ p),
      AnalyticAt ℂ F z ∧ deriv F z = 1/(z-x)) : False := by
  have h := test_annihilated hc hp (fun z hz ↦ (hF z hz).1)
  have h' : (∫ z, 1/(z-x) * barTest p z) = 0 := by
    rw [← h]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : barTest p z = 0
    · simp [hz]
    rw [(hF z (tsupport_barTest _ (subset_tsupport _ hz))).2]
  rw [pole_barTest hc (hp.of_le (by norm_num)) x, hx] at h'
  simp [Real.pi_ne_zero] at h'

end HeunSpectralTrees.Planar
