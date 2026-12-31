module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Local integrability and null sets in holomorphic coordinates
-/

@[expose] public noncomputable section

open Complex MeasureTheory

namespace HeunSpectralTrees.Selection

variable {w : ℂ → ℂ} {K : Set ℂ}

theorem holomorphic_jacobian {z : ℂ} (hw : DifferentiableAt ℂ w z) :
    (fderiv ℝ w z).det = ‖deriv w z‖^2 := by
  rw [(hw.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

theorem integrableOn_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℂ → E} (hk : IsCompact K) (hw : ∀ z ∈ K, AnalyticAt ℂ w z)
    (hinj : Set.InjOn w K) (hd : ∀ z ∈ K, deriv w z ≠ 0)
    (hg : IntegrableOn g (w '' K) volume) : IntegrableOn (fun z ↦ g (w z)) K volume := by
  have h₁ := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    hk.measurableSet (fun z hz ↦ ((hw z hz).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
    hinj g).mp hg
  let v := fun z ↦ (‖deriv w z‖^2)⁻¹
  have hv : ContinuousOn v K := by
    intro z hz
    exact (((hw z hz).deriv.continuousAt.norm.pow 2).inv₀
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (hd z hz)))).continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hv
  have h₂ := Integrable.bdd_smul h₁ C (hv.aestronglyMeasurable hk.measurableSet)
    ((ae_restrict_mem hk.measurableSet).mono hC)
  apply h₂.congr
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  change (‖deriv w z‖^2)⁻¹ • (|(fderiv ℝ w z).det| • g (w z)) = g (w z)
  rw [holomorphic_jacobian (hw z hz).differentiableAt,
    abs_of_nonneg (sq_nonneg ‖deriv w z‖),inv_smul_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hd z hz)))]

end HeunSpectralTrees.Selection
