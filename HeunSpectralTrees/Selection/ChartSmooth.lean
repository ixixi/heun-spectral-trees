module

public import HeunSpectralTrees.Selection.SlopeTransport
public import HeunSpectralTrees.Selection.SlopeLog

/-!
# Regularizing an antiholomorphic derivative with positive sign
-/

@[expose] public noncomputable section

open Filter Topology Metric MeasureTheory ContinuousLinearMap Complex
open scoped Convolution

namespace HeunSpectralTrees.Selection

variable {F : ℂ → ℂ} {U : Set ℂ} {x : ℂ}

/-- Distributional positivity of twice the antiholomorphic derivative. -/
def PositiveBarOn (F : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ p : ℂ → ℝ, HasCompactSupport p → ContDiff ℝ 1 p → (∀ z, 0 ≤ p z) →
    tsupport p ⊆ U → ∃ b : ℝ, 0 ≤ b ∧
      (∫ z, F z * ((fderiv ℝ p z 1 : ℂ) + I * fderiv ℝ p z I)) = -(b : ℂ)

def smoothField (F : ℂ → ℂ) (n : ℕ) : ℂ → ℂ :=
  (smallBump n).normed volume ⋆[lsmul ℝ ℝ, volume] F

theorem ae_smoothField (hF : LocallyIntegrable F volume) :
    ∀ᵐ z ∂volume, Tendsto (fun n ↦ smoothField F n z) atTop (𝓝 (F z)) := by
  have hr : ∀ᶠ n in atTop, (smallBump n).rOut ≤ 2*(smallBump n).rIn :=
    Eventually.of_forall fun _ ↦ by simp [smallBump]; linarith
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable smallBump_tendsto hr hF

theorem contDiff_smoothField (n : ℕ) (hF : LocallyIntegrable F volume) :
    ContDiff ℝ 1 (smoothField F n) :=
  (smallBump n).hasCompactSupport_normed.contDiff_convolution_left
    (lsmul ℝ ℝ) ((smallBump n).contDiff_normed (n := 1)) hF

theorem smoothField_derivative (n : ℕ) (x v : ℂ) (hF : LocallyIntegrable F volume) :
    fderiv ℝ (smoothField F n) x v =
      ∫ z, (fderiv ℝ ((smallBump n).normed volume) (x-z) v) • F z := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := lsmul ℝ ℝ
  let p := (smallBump n).normed volume
  have hc : HasCompactSupport p := (smallBump n).hasCompactSupport_normed
  have hp : ContDiff ℝ 1 p := (smallBump n).contDiff_normed (n := 1)
  have hd := hc.hasFDerivAt_convolution_right L.flip hF hp x
  rw [smoothField,← convolution_flip,hd.fderiv,convolution_precompR_apply _ hF (hc.fderiv ℝ)
    (hp.continuous_fderiv one_ne_zero)]
  rfl

theorem smoothField_barDiff (n : ℕ) (hF : LocallyIntegrable F volume)
    (hpos : PositiveBarOn F U) (hx : closedBall x (smallBump n).rOut ⊆ U) :
    ∃ b : ℝ, 0 ≤ b ∧ barDiff (smoothField F n) x 1 = b := by
  let p := (smallBump n).normed volume
  let q := fun z ↦ p (x-z)
  have hp : ContDiff ℝ 1 p := (smallBump n).contDiff_normed (n := 1)
  have hq : ContDiff ℝ 1 q := hp.comp (contDiff_const.sub contDiff_id)
  have hs : Function.support q ⊆ closedBall x (smallBump n).rOut := by
    intro z hz
    have hpz := (smallBump n).support_normed_eq.subset (show x-z ∈ Function.support p from hz)
    rw [mem_ball,dist_zero_right,← dist_eq_norm,dist_comm] at hpz
    exact mem_closedBall.mpr hpz.le
  have hqc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  obtain ⟨b,hb,h⟩ := hpos q hqc hq (fun _ ↦ (smallBump n).nonneg_normed _)
    ((closure_minimal hs isClosed_closedBall).trans hx)
  have hd (z v : ℂ) : fderiv ℝ q z v = -fderiv ℝ p (x-z) v := by
    have hh := ((hp.differentiable one_ne_zero) (x-z)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub x)
    have he : fderiv ℝ q z = (fderiv ℝ p (x-z)).comp (-(1 : ℂ →L[ℝ] ℂ)) := hh.fderiv
    rw [he]
    simp
  have hi (v : ℂ) : Integrable (fun z ↦ fderiv ℝ p (x-z) v • F z) volume := by
    have he : (fun z ↦ fderiv ℝ p (x-z) v • F z) = fun z ↦ -(fderiv ℝ q z v • F z) := by
      ext z; simp only [hd,neg_smul,neg_neg]
    rw [he]
    exact (hF.integrable_smul_left_of_hasCompactSupport
      ((hq.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hqc.fderiv_apply ℝ v)).neg
  refine ⟨b,hb,?_⟩
  rw [barDiff, mul_one, smoothField_derivative n _ _ hF,smoothField_derivative n _ _ hF,
    ← integral_const_mul,← integral_add (hi 1) ((hi I).const_mul I),← neg_inj,← h,← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [hd,ofReal_neg,real_smul,p]
  ring

end HeunSpectralTrees.Selection
