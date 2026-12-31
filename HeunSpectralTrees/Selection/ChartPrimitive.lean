module

public import HeunSpectralTrees.Selection.SlopeTransport
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-!
# Zero weak derivatives and affine branches on flat charts
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Complex

namespace HeunSpectralTrees.Selection

variable {F : ℂ → ℂ} {H : ℂ → ℝ} {U : Set ℂ} {a : ℂ}

/-- Real directional weak derivative of H in the flat coordinate. -/
def ChartDerivative (H : ℂ → ℝ) (F : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ (v : ℂ) (p : ℂ → ℝ), HasCompactSupport p → ContDiff ℝ 1 p → tsupport p ⊆ U →
    (∫ z, H z * fderiv ℝ p z v) = -(∫ z, (F z*v).re * p z)

theorem affine_chartDerivative (a : ℂ) : ChartDerivative
    (fun z ↦ (a*z).re) (fun _ ↦ a) U := by
  intro v p hc hp _
  let L : ℂ →L[ℝ] ℝ := reCLM.comp (ContinuousLinearMap.mul ℝ ℂ a)
  have hi₀ := L.continuous.locallyIntegrable (μ := volume)
  have hi₁ := (locallyIntegrable_const (L v) (μ := volume)).integrable_smul_right_of_hasCompactSupport
    hp.continuous hc
  have hi₂ := hi₀.integrable_smul_right_of_hasCompactSupport
    ((hp.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))) (hc.fderiv_apply ℝ v)
  have hi₃ := hi₀.integrable_smul_right_of_hasCompactSupport hp.continuous hc
  have hL (z : ℂ) : fderiv ℝ L z = L := L.hasFDerivAt.fderiv
  have hi₁' : Integrable (fun z ↦ fderiv ℝ L z v * p z) volume := by
    simpa only [hL,smul_eq_mul] using hi₁
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁' hi₂ hi₃
    (fun _ _ ↦ L.differentiableAt) (fun z _ ↦ hp.differentiable one_ne_zero z)
  simp only [hL] at he
  exact he

theorem constant_of_weak_zero (ho : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty)
    (hi : LocallyIntegrable H volume) (hC : ContinuousOn H U)
    (h : ∀ (v : ℂ) (p : ℂ → ℝ), HasCompactSupport p → ContDiff ℝ 1 p →
      tsupport p ⊆ U → (∫ z, H z * fderiv ℝ p z v) = 0) :
    ∃ c : ℝ, Set.EqOn H (fun _ ↦ c) U := by
  have h₁ (v : ℂ) : IncreasingIn H v U := fun p h₁ h₂ _ h₃ ↦ (h v p h₁ h₂ h₃).le
  have h₂ (v : ℂ) : IncreasingIn (-H) v U := by
    intro p h₁ h₂ _ h₃
    simp only [Pi.neg_apply, neg_mul, integral_neg, h v p h₁ h₂ h₃,neg_zero,le_refl]
  have hp := ho.measure_pos volume hne
  obtain ⟨x,hx,hx₁,hx₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (ae_restrict_of_ae ((ae_order_of_increasing hi ho hc).and (ae_order_of_increasing hi.neg ho hc)))
  refine ⟨H x,Measure.eqOn_open_of_ae_eq (μ := volume) ?_ ho hC continuousOn_const⟩
  apply (ae_restrict_iff' ho.measurableSet).mpr
  filter_upwards [hx₁ hx,hx₂ hx] with y hy hy' hyU
  exact le_antisymm (neg_le_neg_iff.mp (hy' hyU (h₂ _))) (hy hyU (h₁ _))

theorem chart_affine (ho : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty)
    (hi : LocallyIntegrable H volume) (hC : ContinuousOn H U)
    (h : ChartDerivative H F U) (hF : ∀ᵐ z ∂volume, z ∈ U → F z = a) :
    ∃ c : ℝ, Set.EqOn (fun z ↦ H z - (a*z).re) (fun _ ↦ c) U := by
  have hl : Continuous (fun z : ℂ ↦ (a*z).re) := by fun_prop
  refine constant_of_weak_zero ho hc hne (hi.sub hl.locallyIntegrable)
    (hC.sub hl.continuousOn) ?_
  intro v p h₁ h₂ h₃
  have hcont := (h₂.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  have hs := h₁.fderiv_apply ℝ v
  simp only [sub_mul]
  have hi₁ := hi.integrable_smul_right_of_hasCompactSupport hcont hs
  have hi₂ := hl.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hcont hs (μ := volume)
  simp only [smul_eq_mul] at hi₁ hi₂
  rw [integral_sub hi₁ hi₂,
    h v p h₁ h₂ h₃,affine_chartDerivative a v p h₁ h₂ h₃,sub_eq_zero,neg_inj]
  apply integral_congr_ae
  filter_upwards [hF] with z hz
  by_cases hp : p z = 0
  · simp [hp]
  rw [hz (h₃ (subset_tsupport p hp))]

end HeunSpectralTrees.Selection
