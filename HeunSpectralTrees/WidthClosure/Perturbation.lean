module

public import HeunSpectralTrees.WidthClosure.Reciprocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Perturbation of the quotient equation away from the marked point -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Metric
open scoped Classical

variable {k : ℕ} {X Y : Fin (k+1) → ℂ} {γ : ℝ → ℂ} {s : ℝ}

def drift (k : ℕ) (w e : ℂ) := (1 - w^k + w^k * e) / (k:ℂ)

theorem ratio_product (hk : 2 ≤ k) (h : X ∈ normalizedTies k)
    (hr : RayAt (X,(0:ℂ)) γ) (hs : 0 < s) :
    departureRatio 0 γ s ^ k * recipProd X (γ s)⁻¹ = 1 := by
  have hk' : 0 < k := by omega
  have hm := regular hk h
  obtain ⟨hn,hq⟩ := hr.regular hk' (natDegree_rootPolynomial X) hm hs
  rw [hr.ratio_pow hk' (natDegree_rootPolynomial X) (monic_rootPolynomial X) hm hs,
    sub_zero,div_mul_eq_mul_div,← recipProd_eq X hn,div_self hq]

theorem perturbed_ode (hk : 2 ≤ k) (h : X ∈ normalizedTies k)
    (hr : RayAt (X,(0:ℂ)) γ) (hs : 0 < s) :
    HasDerivAt (departureRatio 0 γ)
      (drift k (departureRatio 0 γ s) (residual X (γ s)⁻¹)) s := by
  have hk' : 0 < k := by omega
  have hc : (k:ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
  have hm := regular hk h
  have hd := natDegree_rootPolynomial X
  have hQ := monic_rootPolynomial X
  obtain ⟨hn,hq⟩ := hr.regular hk' hd hm hs
  have hh := hr.ratio_deriv hk' hd hQ hm hs
  have hr' : (departureRatio 0 γ s)^k * recipGrad X (γ s)⁻¹ =
      γ s * deriv (fun y => (rootPolynomial X).eval y) (γ s) / (rootPolynomial X).eval (γ s) := by
    rw [hr.ratio_pow hk' hd hQ hm hs,sub_zero,recipGrad_eq X hn,pow_succ',
      div_mul_eq_mul_div,mul_assoc]
  have hu := ratio_product hk h hr hs
  rw [sub_zero,← hr'] at hh
  convert hh using 1
  unfold drift residual
  field_simp
  simp only [one_div]
  linear_combination (k:ℂ)*hu

theorem residual_small {Z : ℕ → Fin (k+1) → ℂ} {j : Fin (k+1)} {δ ε : ℝ}
    (hY : Tendsto Z atTop (𝓝 Y)) (hj : ∀ i, i ≠ j → Y i = 0)
    (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ℂ, δ ≤ ‖z‖ → ‖residual (Z n) z⁻¹‖ < ε := by
  have hh : ∀ᶠ X in 𝓝 Y, ∀ z ∈ closedBall (0:ℂ) δ⁻¹, ‖residual X z‖ < ε := by
    apply (isCompact_closedBall (0:ℂ) δ⁻¹).eventually_forall_of_forall_eventually
    intro z _
    exact (continuous_residual k).norm.continuousAt.eventually
      (gt_mem_nhds (by simpa only [residual_zero hj,norm_zero] using he))
  filter_upwards [hY.eventually hh] with n hn z hz
  apply hn
  rw [mem_closedBall_zero_iff,norm_inv]
  exact (inv_le_inv₀ (hδ.trans_le hz) hδ).mpr hz

end HeunSpectralTrees.WidthClosure
