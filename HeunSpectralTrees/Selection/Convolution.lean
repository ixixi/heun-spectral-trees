module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Convolution with a probability on the complex plane
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal

namespace HeunSpectralTrees.Selection

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜]

/-- The argument of the kernel is z minus the integration variable. -/
def average (μ : ProbabilityMeasure ℂ) (f : ℂ → 𝕜) (z : ℂ) : 𝕜 :=
  ∫ x : ℂ, f (z-x) ∂(μ : Measure ℂ)

variable {f g : ℂ → 𝕜} {μ : ProbabilityMeasure ℂ}

theorem measurable_average (μ : ProbabilityMeasure ℂ) (hfm : Measurable f) :
    Measurable (average μ f) := by
  have hm : Measurable (fun p : ℂ × ℂ ↦ f (p.1-p.2)) := by fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (μ : Measure ℂ))).measurable

theorem lintegral_translated (μ : ProbabilityMeasure ℂ) (hfm : Measurable f) :
    (∫⁻ z : ℂ, ∫⁻ x, ‖f (z-x)‖ₑ ∂(μ : Measure ℂ)) = ∫⁻ z, ‖f z‖ₑ := by
  have hm : Measurable (fun p : ℂ × ℂ ↦ ‖f (p.1-p.2)‖ₑ) := by fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [lintegral_sub_right_eq_self (fun z ↦ ‖f z‖ₑ)]
  simp

theorem integrable_translated (μ : ProbabilityMeasure ℂ)
    (hfm : Measurable f) (hf : Integrable f volume) :
    Integrable (fun p : ℂ × ℂ ↦ f (p.1-p.2)) (volume.prod (μ : Measure ℂ)) := by
  have hm : Measurable (fun p : ℂ × ℂ ↦ f (p.1-p.2)) := by fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
  exact (lintegral_translated μ hfm).trans_lt hf.hasFiniteIntegral

/-- Uniform L¹ bound for the approximation error, valid also for any
restriction of the observation measure. -/
theorem eLpNorm_average_sub_le (μ : ProbabilityMeasure ℂ)
    {ν : Measure ℂ} (hν : ν ≤ volume)
    (hfm : Measurable f) (hf : Integrable f volume)
    (hgm : Measurable g) (hg : Integrable g volume) :
    eLpNorm (average μ f - average μ g) 1 ν ≤ ∫⁻ z, ‖f z - g z‖ₑ := by
  refine (eLpNorm_mono_measure _ hν).trans ?_
  rw [eLpNorm_one_eq_lintegral_enorm
    ((measurable_average μ hfm).sub (measurable_average μ hgm)).aestronglyMeasurable]
  refine le_trans ?_ (lintegral_translated μ (hfm.sub hgm)).le
  refine lintegral_mono_ae ?_
  filter_upwards [(integrable_translated μ hfm hf).prod_right_ae,
    (integrable_translated μ hgm hg).prod_right_ae] with z hF hG
  simp only [Pi.sub_apply, average]
  rw [← integral_sub hF hG]
  exact enorm_integral_le_lintegral_enorm _

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] in
theorem bounded_average (μ : ProbabilityMeasure ℂ) (g : ℂ →ᵇ 𝕜) (z : ℂ) :
    ‖average μ g z‖ₑ ≤ ‖g‖ₑ := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have h : ∀ x : ℂ, ‖g (z-x)‖ₑ ≤ ‖g‖ₑ := fun x ↦ by
    exact enorm_le_iff_norm_le.mpr (g.norm_coe_le_norm (z-x))
  simpa using (lintegral_mono (μ := (μ : Measure ℂ)) h)

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] in
theorem tendsto_average_bounded {μs : ℕ → ProbabilityMeasure ℂ}
    (hw : Tendsto μs atTop (𝓝 μ)) (g : ℂ →ᵇ 𝕜) (z : ℂ) :
    Tendsto (fun i ↦ average (μs i) g z) atTop (𝓝 (average μ g z)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).mp hw
    (g.compContinuous ⟨fun x : ℂ ↦ z-x, by fun_prop⟩)

theorem tendsto_eLpNorm_average_bounded {μs : ℕ → ProbabilityMeasure ℂ}
    (hw : Tendsto μs atTop (𝓝 μ)) (g : ℂ →ᵇ 𝕜)
    (ν : Measure ℂ) [IsFiniteMeasure ν] :
    Tendsto (fun i ↦ eLpNorm (average (μs i) g - average μ g) 1 ν) atTop (𝓝 0) := by
  have hm (i : ℕ) := (measurable_average (μs i) g.continuous.measurable).sub
    (measurable_average μ g.continuous.measurable)
  simp_rw [eLpNorm_one_eq_lintegral_enorm (hm _).aestronglyMeasurable]
  have hh := tendsto_lintegral_of_dominated_convergence (μ := ν)
    (F := fun i z ↦ ‖average (μs i) g z - average μ g z‖ₑ) (f := fun _ ↦ 0)
    (fun _ ↦ ‖g‖ₑ + ‖g‖ₑ) (fun i ↦ (hm i).enorm)
    (fun i ↦ .of_forall fun z ↦ enorm_sub_le.trans
      (add_le_add (bounded_average _ _ _) (bounded_average _ _ _)))
    (by rw [lintegral_const]; finiteness)
    (.of_forall fun z ↦ by
      simpa only [sub_self, enorm_zero] using
        ((tendsto_average_bounded hw g z).sub (tendsto_const_nhds (x := average μ g z))).enorm)
  simpa only [lintegral_zero, Pi.sub_apply] using hh

end HeunSpectralTrees.Selection
