module

public import HeunSpectralTrees.Selection.Convolution
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-!
# Determining a measure by convolutions at arbitrarily small scales
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric

namespace HeunSpectralTrees.Selection

variable {μ ν : ProbabilityMeasure ℂ}

private theorem average_test_bound (μ : ProbabilityMeasure ℂ)
    (f : CompactlySupportedContinuousMap ℂ ℝ) {r ε : ℝ}
    (hf : ∀ x y : ℂ, dist x y < r → dist (f x) (f y) < ε)
    {h : ℂ → ℝ} (hm : Measurable h) (hi : Integrable h volume) (hp : ∀ z, 0 ≤ h z)
    (hs : ∀ z, r ≤ ‖z‖ → h z = 0) :
    ‖(∫ z : ℂ, f z * average μ h z) -
      (∫ x, f x ∂(μ : Measure ℂ)) * (∫ z, h z)‖ ≤ ε * (∫ z, h z) := by
  let ρ := (volume : Measure ℂ).prod (μ : Measure ℂ)
  let g (p : ℂ × ℂ) := h (p.1-p.2)
  have hg : Integrable g ρ := integrable_translated μ hm hi
  have hb (x : ℂ) : ‖f x‖ ≤ ‖f.toBoundedContinuousFunction‖ :=
    f.toBoundedContinuousFunction.norm_coe_le_norm x
  have h₁ : Integrable (fun p ↦ f p.1 * g p) ρ :=
    hg.bdd_mul (f.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (.of_forall fun p ↦ hb p.1)
  have h₂ : Integrable (fun p ↦ f p.2 * g p) ρ :=
    hg.bdd_mul (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (.of_forall fun p ↦ hb p.2)
  have hleft : (∫ p, f p.1 * g p ∂ρ) = ∫ z : ℂ, f z * average μ h z := by
    rw [integral_prod _ h₁]
    simp only [g, integral_const_mul, average]
  have hright : (∫ p, f p.2 * g p ∂ρ) =
      (∫ x, f x ∂(μ : Measure ℂ)) * (∫ z, h z) := by
    rw [integral_prod_symm _ h₂]
    simp only [g, integral_const_mul, integral_sub_right_eq_self h, integral_mul_const]
  have hnorm : (∫ p, g p ∂ρ) = ∫ z, h z := by
    rw [integral_prod_symm _ hg]
    simp only [g, integral_sub_right_eq_self h, integral_const, probReal_univ, one_smul]
  rw [← hleft, ← hright, ← integral_sub h₁ h₂, ← hnorm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.const_mul ε) (.of_forall fun p ↦ ?_)
  rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hp _)]
  by_cases hxy : dist p.1 p.2 < r
  · exact mul_le_mul_of_nonneg_right
      (by simpa only [dist_eq_norm] using (hf _ _ hxy).le) (hp _)
  · have hz : g p = 0 := hs _ (by rwa [← dist_eq_norm, ← not_lt])
    simp only [show h (p.1-p.2) = 0 from hz, hz, mul_zero, le_refl]

theorem eq_of_ae_average_eq
    (h : ∀ r : ℝ, 0 < r → ∃ g : ℂ → ℝ, Measurable g ∧ Integrable g volume ∧
      (∀ z, 0 ≤ g z) ∧ 0 < (∫ z, g z) ∧ (∀ z, r ≤ ‖z‖ → g z = 0) ∧
      average μ g =ᵐ[volume] average ν g) :
    μ = ν := by
  apply Subtype.ext
  change (μ : Measure ℂ) = (ν : Measure ℂ)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  by_contra hne
  let u := ∫ x, f x ∂(μ : Measure ℂ)
  let v := ∫ x, f x ∂(ν : Measure ℂ)
  have hd : 0 < ‖u-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨r,hr,hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactlySupportedContinuousMapClass.uniformContinuous f) (‖u-v‖ / 3) (by positivity)
  obtain ⟨g,hm,hi,hp,hpos,hs,heq⟩ := h r hr
  have hf' (x y : ℂ) := @hf x y
  have hu := average_test_bound μ f hf' hm hi hp hs
  have hv := average_test_bound ν f hf' hm hi hp hs
  have ho : (∫ z : ℂ, f z * average μ g z) = ∫ z : ℂ, f z * average ν g z := by
    apply integral_congr_ae
    filter_upwards [heq] with z hz
    rw [hz]
  rw [ho, norm_sub_rev] at hu
  have hb := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hu hv)
  change ‖u * (∫ z, g z) - v * (∫ z, g z)‖ ≤ _ at hb
  rw [← sub_mul, norm_mul, Real.norm_of_nonneg hpos.le] at hb
  linarith [mul_pos hd hpos]

end HeunSpectralTrees.Selection
