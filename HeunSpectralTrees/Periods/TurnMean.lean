module

public import HeunSpectralTrees.Periods.TurnIntegral
public import HeunSpectralTrees.Periods.RaySupport

/-! # Angular displacements along a compact subarc have mean zero -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Geometry Complex MeasureTheory Metric Selection
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ : ℝ → ℂ} {μ : ProbabilityMeasure ℂ} {x y : ℝ}

theorem turn_mean (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) (hx : 0 < x) (y : ℝ) :
    Integrable (turnIntegral γ x y) (μ : Measure ℂ) ∧
      (∫ w, turnIntegral γ x y w ∂(μ : Measure ℂ)) = 0 := by
  let f := fun (u : ℝ) (w : ℂ) ↦ deriv γ u / (γ u-w)
  let g := fun u w ↦ (f u w).im
  let K := (μ : Measure ℂ).support
  have hr := Measure.restrict_eq_self_of_ae_mem (μ := (μ : Measure ℂ)) (s := K)
    Measure.support_mem_ae
  have hc : ContinuousOn (Function.uncurry f) (Icc x y ×ˢ K) := by
    have h₁ : ContinuousOn (deriv γ) (Icc x y) := fun _ h ↦
      (hγ.acceleration hk hd hm (hx.trans_le h.1)).continuousAt.continuousWithinAt
    refine (h₁.comp continuous_fst.continuousOn (fun _ h ↦ h.1)).div
      ((hγ.2.1.comp continuous_fst).sub continuous_snd).continuousOn ?_
    intro u hu
    exact sub_ne_zero.mpr (fun h ↦
      (ray_auxiliary_cauchy hγ hk hd hQ hm hs he (hx.trans_le hu.1.1)).1
        (show γ u.1 ∈ K from h.symm ▸ hu.2))
  have hi : Integrable (Function.uncurry g) ((volume.restrict (Icc x y)).prod (μ : Measure ℂ)) := by
    rw [← hr,Measure.prod_restrict]
    exact (continuous_im.comp_continuousOn hc).integrableOn_compact (isCompact_Icc.prod hs)
  refine ⟨hi.integral_prod_right, (integral_integral_swap (f := g) hi).symm.trans ?_⟩
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hc' : ContinuousOn (f u) K :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hw ↦ ⟨hu,hw⟩
  have hi' : Integrable (f u) (μ : Measure ℂ) := by
    rw [← hr]
    exact hc'.integrableOn_compact hs
  have hz := (ray_auxiliary_cauchy hγ hk hd hQ hm hs he (hx.trans_le hu.1)).2
  have hf : (∫ w, f u w ∂(μ : Measure ℂ)) = 1 := by
    rw [← hz,cauchy,← integral_mul_const]
    simp only [f,div_eq_inv_mul,mul_one]
  exact (integral_im hi').trans ((congrArg Complex.im hf).trans one_im)

end HeunSpectralTrees.Periods
