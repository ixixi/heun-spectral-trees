module

public import HeunSpectralTrees.Selection.SlopeTest
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Stability of the directional inequality under bounded limits
-/

@[expose] public noncomputable section

open MeasureTheory Complex Filter Topology Metric

namespace HeunSpectralTrees.Selection

variable {F φ : ℂ → ℂ} {v a : ℂ}

theorem contDiffAt_slopeLog (m : ℕ) {z : ℂ} (hz : z.re ≤ 0) :
    ContDiffAt ℝ 1 (slopeLog m) z := by
  have ht : ContDiffAt ℂ 1 (fun u : ℂ ↦ (slopeEps m:ℂ)-u) z := by fun_prop
  exact (contDiffAt_const.mul ((Complex.contDiffAt_log (slopeLog_slit m hz)).comp z ht) :
    ContDiffAt ℂ 1 (slopeLog m) z).restrict_scalars ℝ

theorem slopeLog_test (m : ℕ)
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ)
    (hp : ∀ z, ∃ b : ℝ, 0 ≤ b ∧ φ z = b)
    (hd : ∀ z ∈ tsupport φ, ContDiffAt ℝ 1 F z)
    (hcut : ∀ z ∈ tsupport φ, (v*(F z-a)).re ≤ 0)
    (hbar : ∀ z ∈ tsupport φ, ∃ b : ℝ, 0 ≤ b ∧ barDiff F z 1 = b) :
    (∫ z, slopeLog m (v*(F z-a)) * barDiff φ z v).re ≤ 0 := by
  refine test_barDiff_nonpos hc hφ hp ?_ ?_
  · intro z hz
    have ht : ContDiffAt ℝ 1 (fun z ↦ v*(F z-a)) z :=
      contDiffAt_const.mul ((hd z hz).sub contDiffAt_const)
    exact (contDiffAt_slopeLog m (hcut z hz)).comp (f := fun z ↦ v*(F z-a)) z ht
  · intro z hz
    obtain ⟨_,hb,he⟩ := hbar z hz
    exact slopeLog_barDiff_nonneg m ((hd z hz).differentiableAt one_ne_zero)
      (hcut z hz) hb he

theorem barDiff_outside (v : ℂ) {z : ℂ} (hz : z ∉ tsupport φ) :
    barDiff φ z v = 0 := by
  simp only [barDiff, fderiv_of_notMem_tsupport ℝ hz, zero_apply,
    mul_zero,add_zero]

theorem integrable_barDiff (v : ℂ) (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) :
    Integrable (fun z ↦ barDiff φ z v) volume := by
  have hi (w : ℂ) : Integrable (fun z ↦ fderiv ℝ φ z w) volume :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ w)
  exact (hi v).add ((hi (I*v)).const_mul _)

theorem test_pass {G : ℕ → ℂ → ℂ} {b : ℝ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ)
    (hmeas : ∀ n, Measurable (G n))
    (hb : ∀ᶠ n in atTop, ∀ᵐ z ∂volume, z ∈ tsupport φ → ‖G n z‖ ≤ b)
    (ht : ∀ᵐ z ∂volume, z ∈ tsupport φ → Tendsto (fun n ↦ G n z) atTop (𝓝 (F z)))
    (hp : ∀ n, (∫ z, G n z * barDiff φ z v).re ≤ 0) :
    (∫ z, F z * barDiff φ z v).re ≤ 0 := by
  have hi := integrable_barDiff v hc hφ
  have hl : Tendsto (fun n ↦ ∫ z, G n z * barDiff φ z v) atTop
      (𝓝 (∫ z, F z * barDiff φ z v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ b * ‖barDiff φ z v‖)
      (Eventually.of_forall fun n ↦ (hmeas n).aestronglyMeasurable.mul hi.aestronglyMeasurable)
      ?_ (hi.norm.const_mul b) ?_
    · filter_upwards [hb] with n hn
      filter_upwards [hn] with z hz
      by_cases h : z ∈ tsupport φ
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hz h) (norm_nonneg _)
      · simp [barDiff_outside v h]
    · filter_upwards [ht] with z hz
      by_cases h : z ∈ tsupport φ
      · exact (hz h).mul tendsto_const_nhds
      · simp [barDiff_outside v h]
  exact le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hl)
    (Eventually.of_forall hp)

end HeunSpectralTrees.Selection
