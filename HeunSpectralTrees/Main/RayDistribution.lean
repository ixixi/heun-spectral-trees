module

public import HeunSpectralTrees.Main.RaySource
import Mathlib.Tactic.Ring

/-! # The rational covariant derivative as a planar distribution -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology
variable {φ : ℂ → ℂ} {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ : ℝ → ℂ} {ξ : Fin (k+1) → ℂ}

/-- The test is compactly supported away from the singular points of the
connection. Its support may meet any number of regular portions of the ray. -/
theorem ray_distribution (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ))
    (hc : HasCompactSupport φ) (hp : ContDiff ℝ 1 φ)
    (hs : ∀ z ∈ tsupport φ, z ≠ t ∧ Q.eval z ≠ 0) :
    (∫ z, rationalPart ξ t (rayField γ) z * φ z) +
      (∫ z, rayField γ z * (connection k Q t z * φ z)) +
      (∫ z, rayField γ z * holTest φ z) / 2 =
      (Real.pi:ℂ) * ∫ s in Ioi (0:ℝ), source γ φ s := by
  obtain ⟨hC,hP⟩ := holTest_regular hc hp
  obtain ⟨_,hi,ei⟩ := field_fubini hγ hk hd hQ hm hq (φ := fun z => connection k Q t z * φ z) hc.mul_left
    (connection_continuous k hp.continuous hs)
  obtain ⟨_,hj,ej⟩ := field_fubini hγ hk hd hQ hm hq hC hP
  obtain ⟨hr,er⟩ := pairing_on_ray hγ hk hd hQ hm hq hξ (poleMoment φ)
  obtain ⟨_,eq⟩ := pairing_integral ξ t (rayField γ) hc hp.continuous
  have ht := source_integrable hγ hk hd hQ hm hc hp.continuous
  have hdv := pole_product_derivative hγ hk hd hQ hm hξ hc hp hs
  have h₀ := (reciprocal_start hγ hk hd hQ hm hq).mul
    ((poleMoment_diff hc hp).continuous.continuousAt.tendsto.comp hγ.tendsto_start)
  have he := (reciprocal_end hγ hk hd hQ hm).mul (poleMoment_decay hc hp.continuous
    (hγ.escape hk hd hQ hm))
  rw [zero_mul] at h₀ he
  have huv := ((hi.sub hr).add (hj.div_const (2:ℂ))).sub (ht.const_mul (Real.pi:ℂ))
  have h := ray_ftc hdv h₀ he huv
  have h₁ := integral_sub ((hi.sub hr).add (hj.div_const (2:ℂ))) (ht.const_mul (Real.pi:ℂ))
  have h₂ := integral_add (hi.sub hr) (hj.div_const (2:ℂ))
  simp only [Pi.add_apply,Pi.sub_apply] at h₁ h₂
  rw [h₁,h₂,integral_sub hi hr,integral_div,integral_const_mul,er,← ej,← ei,
    pairing_comm,←eq,sub_neg_eq_add,add_comm (∫ z, rayField γ z * (connection k Q t z * φ z))] at h
  exact sub_eq_zero.mp h

end HeunSpectralTrees.Energy
