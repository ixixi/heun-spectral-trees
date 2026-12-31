module

public import HeunSpectralTrees.Selection.RankVariation
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A first integral for relations between action differentials
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t w : ℂ}
  {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {c : ι → ℂ}

def rayCombination (Γ : ι → ℝ → ℂ) (c : ι → ℂ) (w : ℂ) :=
  ∑ i, c i * rayMoment (Γ i) w

theorem rayCombination_deriv (hγ : ∀ i, IsShortestRay k (rootPolynomial ξ) t (Γ i))
    (hk : 0 < k) (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (hw' : ∀ i, w ∉ range (Γ i)) (c : ι → ℂ) :
    HasDerivAt (rayCombination Γ c) (∑ i, c i * deriv (rayMoment (Γ i)) w) w := by
  refine HasDerivAt.fun_sum (A := fun i z ↦ c i * rayMoment (Γ i) z) fun i _ ↦ ?_
  exact (rayMoment_derivative (hγ i) hk (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) hm (hw' i)).2.differentiableAt.hasDerivAt.const_mul _

theorem rayCombination_variation (hγ : ∀ i, IsShortestRay k (rootPolynomial ξ) t (Γ i))
    (hk : 0 < k) (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ht : (rootPolynomial ξ).eval t ≠ 0) (hw : (rootPolynomial ξ).eval w ≠ 0)
    (hw' : ∀ i, w ∉ range (Γ i)) (hc : ∀ j, rayCombination Γ c (ξ j) = 0) :
    ((k:ℂ)*(t-w)) * deriv (rayCombination Γ c) w +
      variationScale ξ t w * rayCombination Γ c w = 0 := by
  have h : ∑ i, c i * (((k:ℂ)*(t-w)) * deriv (rayMoment (Γ i)) w +
      variationScale ξ t w * rayMoment (Γ i) w +
      ∑ j, (ξ j-t)/(w-ξ j) * rayMoment (Γ i) (ξ j)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [rayMoment_variation (hγ i) hk hm ht hw (hw' i),mul_zero]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib] at h
  have hzero : ∑ i, ∑ j, c i * ((ξ j-t)/(w-ξ j) * rayMoment (Γ i) (ξ j)) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp_rw [mul_left_comm (c _) ((ξ j-t)/(w-ξ j)), ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (hc j)
  rw [hzero,add_zero] at h
  rw [(rayCombination_deriv hγ hk hm hw' c).deriv]
  simpa only [rayCombination,Finset.mul_sum,mul_left_comm (c _) ((k:ℂ)*(t-w)),
    mul_left_comm (c _) (variationScale ξ t w)] using h

theorem variation_zero_deriv {f : ℂ → ℂ} (hk : 0 < k)
    (hf : DifferentiableAt ℂ f w) (ht : w ≠ t)
    (h₁ : (rootPolynomial ξ).eval w = 0 → f w = 0)
    (h₂ : (rootPolynomial ξ).eval w ≠ 0 →
      ((k:ℂ)*(t-w)) * deriv f w + variationScale ξ t w * f w = 0) :
    HasDerivAt (fun z ↦ f z ^ k * (rootPolynomial ξ).eval z / (z-t)) 0 w := by
  have he := (((hf.hasDerivAt.fun_pow k).fun_mul
    ((rootPolynomial ξ).differentiable w).hasDerivAt).fun_div
    ((hasDerivAt_id' w).sub_const t) (sub_ne_zero.mpr ht))
  apply he.congr_deriv
  by_cases hw : (rootPolynomial ξ).eval w = 0
  · simp [hw,h₁ hw,zero_pow hk.ne']
  have h := h₂ hw
  rw [variationScale, ← root_log_deriv ξ w hw] at h
  have hwn := sub_ne_zero.mpr ht
  field_simp at h ⊢
  linear_combination -(f w ^ (k-1)) * h +
    ((w-t)*deriv (fun z ↦ (rootPolynomial ξ).eval z) w-(rootPolynomial ξ).eval w) *
      (pow_sub_one_mul hk.ne' (f w)).symm

end HeunSpectralTrees.Selection
