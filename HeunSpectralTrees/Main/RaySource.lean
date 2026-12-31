module

public import HeunSpectralTrees.Main.RayConnection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The ray source with its tangent phase -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex
open scoped ComplexConjugate
variable {φ : ℂ → ℂ} {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ : ℝ → ℂ} {ξ : Fin (k+1) → ℂ}

def source (γ : ℝ → ℂ) (φ : ℂ → ℂ) (s : ℝ) : ℂ :=
  conj (deriv γ s) / deriv γ s * φ (γ s)

theorem source_integrable (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hc : HasCompactSupport φ) (hp : Continuous φ) :
    IntegrableOn (source γ φ) (Ioi 0) := by
  obtain ⟨C,hC⟩ := hc.isCompact.exists_bound_of_continuousOn
    (continuousOn_id' (s := tsupport φ))
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((hγ.escape hk hd hQ hm).eventually (eventually_gt_atTop C))
  have hi : IntegrableOn (fun s => φ (γ s)) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine (integrableOn_iff_integrable_of_support_subset (s := Icc 0 T) ?_).mp ?_
    · intro s hs
      rw [support_indicator] at hs
      exact ⟨le_of_lt hs.1, le_of_not_ge fun h =>
        (hT s h).not_ge (hC _ (subset_tsupport φ hs.2))⟩
    · exact ((hp.comp hγ.2.1).continuousOn.integrableOn_compact isCompact_Icc).indicator
        measurableSet_Ioi
  refine hi.bdd_mul (c := 1) (Measurable.aestronglyMeasurable
    ((continuous_star.measurable.comp (measurable_deriv γ)).div (measurable_deriv γ))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h := norm_ne_zero_iff.mpr (hγ.velocity_ne_zero hk hd hQ hm hs)
  change ‖conj (deriv γ s) / deriv γ s‖ ≤ 1
  rw [norm_div,norm_conj,div_self h]

theorem pole_product_derivative (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hξ : Q.roots = ↑(List.ofFn ξ))
    (hc : HasCompactSupport φ) (hp : ContDiff ℝ 1 φ)
    (hs : ∀ z ∈ tsupport φ, z ≠ t ∧ Q.eval z ≠ 0)
    (s : ℝ) (h : 0 < s) :
    HasDerivAt (fun r => (deriv γ r)⁻¹ * poleMoment φ (γ r))
      ((poleMoment (fun z => connection k Q t z * φ z) (γ s) -
        rationalPart ξ t (poleMoment φ) (γ s)) + poleMoment (holTest φ) (γ s) / 2 -
        (Real.pi:ℂ) * source γ φ s) s := by
  obtain ⟨hu,hq⟩ := hγ.regular hk hd hm h
  have v := hγ.velocity_ne_zero hk hd hQ hm h
  have ht := ((poleMoment_diff hc hp).differentiable one_ne_zero
    (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ.differentiableAt hk hd hm h).hasDerivAt
  have hm' := poleMoment_identity hc hp (γ s) (deriv γ s)
  rw [← connection_pole hξ hu hq hc hp.continuous hs]
  convert (reciprocal_velocity hk hd hQ hm hγ h).fun_mul ht using 1
  · rfl
  unfold source
  try dsimp only [Function.comp_apply]
  rw [show fderiv ℝ (poleMoment φ) (γ s) (deriv γ s) = _ from (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr ((mul_comm ..).trans hm')]
  push_cast
  field_simp
  ring

end HeunSpectralTrees.Energy
