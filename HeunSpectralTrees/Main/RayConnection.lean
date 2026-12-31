module

public import HeunSpectralTrees.Main.RayPairing
import Mathlib.Tactic.Ring

/-! # The connection acting on test functions -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex
variable {φ : ℂ → ℂ} {k : ℕ} {Q : ℂ[X]} {t u : ℂ} {γ : ℝ → ℂ} {ξ : Fin (k+1) → ℂ}

theorem connection_continuous (k : ℕ) (hp : Continuous φ)
    (hs : ∀ z ∈ tsupport φ, z ≠ t ∧ Q.eval z ≠ 0) :
    Continuous (fun z => connection k Q t z * φ z) := by
  refine continuous_of_tsupport fun z hz => ?_
  obtain ⟨ht,hq⟩ := hs z (tsupport_mul_subset_right (f := connection k Q t) (g := φ) hz)
  unfold connection
  have hc : ContinuousAt (fun z => Q.derivative.eval z / Q.eval z) z :=
    Q.derivative.continuous.continuousAt.div Q.continuous.continuousAt hq
  have hd : ContinuousAt (fun z : ℂ => 1/(z-t)) z :=
    continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr ht)
  exact ((hd.sub hc).div_const _).mul hp.continuousAt

theorem connection_pole (hξ : Q.roots = ↑(List.ofFn ξ)) (hu : u ≠ t) (hq : Q.eval u ≠ 0)
    (hc : HasCompactSupport φ) (hp : Continuous φ)
    (hs : ∀ z ∈ tsupport φ, z ≠ t ∧ Q.eval z ≠ 0) :
    connection k Q t u * poleMoment φ u =
      poleMoment (fun z => connection k Q t z * φ z) u - rationalPart ξ t (poleMoment φ) u := by
  have h₁ := connection_continuous k hp hs
  have h₂ : HasCompactSupport (fun z => connection k Q t z * φ z) := hc.mul_left
  have hi := pole_test_integrable h₁ h₂.isCompact (subset_tsupport _) u
  let F : ℂ → ℂ := fun w => 1/(w-u)
  obtain ⟨hj,he⟩ := pairing_integral ξ t F hc hp
  rw [pairing_comm] at he
  have hr : pairing ξ t (poleMoment φ) F = -rationalPart ξ t (poleMoment φ) u := by
    have aux (w : ℂ) : poleMoment φ w * F w = -(poleMoment φ w / (u-w)) := by
      unfold F
      rw [← neg_sub u w,div_neg_eq_neg_div,mul_neg,mul_one_div]
    unfold pairing rationalPart
    simp_rw [aux,Finset.sum_neg_distrib]
    ring
  rw [sub_eq_add_neg,← hr,← he,poleMoment,poleMoment,← integral_const_mul,← integral_add hi hj]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure ℂ).ae_ne u] with z hz
  by_cases h : φ z = 0
  · simp [h]
  obtain ⟨ht,hQ⟩ := hs z (subset_tsupport _ h)
  unfold F
  rw [← divided_connection hξ ht hu hQ hq hz]
  ring

theorem holTest_regular (hc : HasCompactSupport φ) (hp : ContDiff ℝ 1 φ) :
    HasCompactSupport (holTest φ) ∧ Continuous (holTest φ) := by
  have h (a : ℂ) : Continuous (fun z => fderiv ℝ φ z a) :=
    (hp.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨HasCompactSupport.of_support_subset_isCompact hc.isCompact ?_,
    (h 1).sub (continuous_const.mul (h I))⟩
  intro z hz
  by_contra hh
  apply hz
  simp [holTest,fderiv_of_notMem_tsupport ℝ hh]

end HeunSpectralTrees.Energy
