module

public import HeunSpectralTrees.Selection.RankDerivative
public import HeunSpectralTrees.Geometry.InitialScale
public import HeunSpectralTrees.Geometry.Labelled
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A primitive vanishing at both ends and the logarithmic derivative of Q
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {γ : ℝ → ℂ}

def rayPrimitive (t w : ℂ) (γ : ℝ → ℂ) (s : ℝ) : ℂ :=
  departureRatio t γ s / (γ s-w)

theorem rayPrimitive_start (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0) (hw : w ∉ range γ) :
    ContinuousWithinAt (rayPrimitive t w γ) (Ici 0) 0 ∧ rayPrimitive t w γ 0 = 0 := by
  have hn : γ 0-w ≠ 0 := sub_ne_zero.mpr (fun h ↦ hw ⟨0,h⟩)
  refine ⟨?_,by simp [rayPrimitive,departureRatio,hγ.1 0 le_rfl]⟩
  apply ContinuousWithinAt.div _ ((hγ.2.1.sub continuous_const).continuousWithinAt) hn
  rw [show Ici (0:ℝ) = insert 0 (Ioi 0) by ext x; simp [le_iff_eq_or_lt,eq_comm],continuousWithinAt_insert_self]
  exact hγ.ratio_continuous hk hd hQ hm ht

theorem rayPrimitive_end (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (w : ℂ) :
    Tendsto (rayPrimitive t w γ) atTop (𝓝 0) := by
  have hg := hγ.escape hk hd hQ hm
  have hi : Tendsto (fun s ↦ (γ s)⁻¹) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp hg
  have he := (endFactor_differentiable k hQ t).continuousAt.tendsto.comp hi
  rw [endFactor_zero k hQ t] at he
  have hw := (hi.const_mul w).const_sub 1
  have ht := (hi.const_mul t).const_sub 1
  rw [mul_zero,sub_zero] at hw ht
  have hh := ((ht.mul he).mul hi).div hw one_ne_zero
  rw [mul_zero,zero_div] at hh
  apply hh.congr'
  filter_upwards [hγ.end_velocity hk hd hQ hm,hg.eventually (eventually_gt_atTop 0)] with s hs hs'
  have hn := norm_pos_iff.mp hs'
  dsimp only [rayPrimitive,departureRatio,Function.comp_apply,Pi.div_apply]
  rw [hs.1.deriv,div_inv_eq_mul,endDifferential]
  rw [show 1 - w * (γ s)⁻¹ = (γ s - w) / γ s by field_simp,
    show 1 - t * (γ s)⁻¹ = (γ s - t) / γ s by field_simp]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem root_log_deriv (ξ : Fin (k+1) → ℂ) (w : ℂ)
    (hw : (rootPolynomial ξ).eval w ≠ 0) :
    deriv (fun z ↦ (rootPolynomial ξ).eval z) w / (rootPolynomial ξ).eval w =
      ∑ i, 1 / (w-ξ i) := by
  have hn : ∀ i ∈ Finset.univ, w-ξ i ≠ 0 := by
    rw [eval_rootPolynomial,Finset.prod_ne_zero_iff] at hw
    exact hw
  have h := logDeriv_fun_prod (f := fun i (z : ℂ) ↦ z-ξ i) hn
    (fun i _ ↦ (hasDerivAt_id' w).sub_const (ξ i) |>.differentiableAt)
  simp only [logDeriv_apply,show ∀ i, deriv (fun z : ℂ ↦ z-ξ i) w = 1 from
    fun i ↦ ((hasDerivAt_id' w).sub_const (ξ i)).deriv] at h
  simpa only [eval_rootPolynomial] using h

end HeunSpectralTrees.Selection
