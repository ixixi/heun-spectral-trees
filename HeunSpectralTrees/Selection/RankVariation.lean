module

public import HeunSpectralTrees.Selection.RankPrimitive
public import HeunSpectralTrees.Selection.RankAlgebra
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The first-order equation satisfied by each ray moment
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t w : ℂ} {γ : ℝ → ℂ}

theorem rank_root_off_ray (hγ : IsShortestRay k (rootPolynomial ξ) t γ)
    (hk : 0 < k) (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ht : (rootPolynomial ξ).eval t ≠ 0) (j : Fin (k+1)) : ξ j ∉ range γ := by
  rintro ⟨s,hs⟩
  have h : (rootPolynomial ξ).eval (γ s) ≠ 0 := by
    rcases le_or_gt s 0 with h|h
    · rwa [hγ.1 s h]
    exact (hγ.regular hk (natDegree_rootPolynomial ξ) hm h).2
  rw [eval_rootPolynomial,Finset.prod_ne_zero_iff] at h
  exact h j (Finset.mem_univ _) (sub_eq_zero.mpr hs)

theorem rayPrimitive_deriv (hγ : IsShortestRay k (rootPolynomial ξ) t γ)
    (hk : 0 < k) (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (hw : (rootPolynomial ξ).eval w ≠ 0) (hw' : w ∉ range γ) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun r ↦ (k:ℂ)*rayPrimitive t w γ r)
      (((k:ℂ)*(t-w)) * (1/(γ s-w)^2) + variationScale ξ t w * (1/(γ s-w)) +
        ∑ j, (ξ j-t)/(w-ξ j) * (1/(γ s-ξ j))) s := by
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  have hvel := hγ.velocity_ne_zero hk hd hQ hm hs
  have hz := (hγ.regular hk hd hm hs).2
  have hp := hγ.ratio_deriv hk hd hQ hm hs
  have he := root_log_deriv ξ _ hz
  rw [mul_div_assoc,he] at hp
  have hne : γ s ≠ w := fun h ↦ hw' ⟨s,h⟩
  have hg := ((hγ.differentiableAt hk hd hm hs).hasDerivAt.sub_const w)
  rw [← variation_identity (t := t) hk hvel hz hw hne]
  exact (hp.fun_div hg (sub_ne_zero.mpr hne)).const_mul (k:ℂ)

theorem rayMoment_variation (hγ : IsShortestRay k (rootPolynomial ξ) t γ)
    (hk : 0 < k) (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ht : (rootPolynomial ξ).eval t ≠ 0)
    (hw : (rootPolynomial ξ).eval w ≠ 0) (hw' : w ∉ range γ) :
    ((k:ℂ)*(t-w)) * deriv (rayMoment γ) w + variationScale ξ t w * rayMoment γ w +
      ∑ j, (ξ j-t)/(w-ξ j) * rayMoment γ (ξ j) = 0 := by
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  obtain ⟨hi,hdw⟩ := rayMoment_derivative hγ hk hd hQ hm hw'
  have hj := ray_moment_integrable hγ hk hd hQ hm hw'
  have hl (j : Fin (k+1)) := ray_moment_integrable hγ hk hd hQ hm
    (rank_root_off_ray hγ hk hm ht j)
  have h₁ := hi.const_mul ((k:ℂ)*(t-w))
  have h₂ := hj.const_mul (variationScale ξ t w)
  have h₃ (j : Fin (k+1)) := (hl j).const_mul ((ξ j-t)/(w-ξ j))
  have h₄ := integrable_finsetSum Finset.univ (fun j _ ↦ h₃ j)
  obtain ⟨hc,h₀⟩ := rayPrimitive_start hγ hk hd hQ hm ht hw'
  have he := (rayPrimitive_end hγ hk hd hQ hm w).const_mul (k:ℂ)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (hc.const_mul (k:ℂ))
    (rayPrimitive_deriv hγ hk hm hw hw') ((h₁.add h₂).add h₄) he
  have hadd := integral_add (h₁.add h₂) h₄
  simp only [Pi.add_apply] at hadd
  rw [h₀,mul_zero,sub_zero,hadd,integral_add h₁ h₂,
    integral_finsetSum _ (fun j _ ↦ h₃ j)] at h
  simp only [integral_const_mul] at h
  rw [hdw.deriv]
  exact h

end HeunSpectralTrees.Selection
