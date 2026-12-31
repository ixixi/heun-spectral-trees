module

public import HeunSpectralTrees.Geometry.TrialDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A power bound for the cost of following a tail of an old ray -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open MeasureTheory
open scoped Interval
variable {k m : ℕ} {Q P : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ} {s r p C : ℝ}

theorem integral_power_tail (hp : 1 < p) (hs : 0 < s) (hr : s ≤ r) :
    (∫ x in s..r, x^(-p)) ≤ s^(1-p)/(p-1) := by
  have hn : (0:ℝ) ∉ [[s,r]] := by
    rw [uIcc_of_le hr]
    exact fun h => hs.not_ge h.1
  rw [integral_rpow (Or.inr ⟨by linarith,hn⟩),show -p+1 = 1-p by ring,
    show (1:ℝ)-p = -(p-1) by ring,div_neg,← neg_div,neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (hs.le.trans hr) _))
    (sub_nonneg.mpr hp.le)

theorem IsShortestRay.trial_segment (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hp : 1 < p) (hC : 0 < C) (hs : 0 < s) (hr : s ≤ r)
    (h : ∀ x ≥ s, x^p/‖γ x-t‖ ≤ C) (b : ℂ) :
    distanceTo k Q (t+b) (γ s) {γ r} ≤ r-s + ‖b‖*C*(s^(1-p)/(p-1)) := by
  have h₁ : ContinuousOn (fun x : ℝ => x^(-p)) (Icc s r) :=
    continuousOn_id.rpow_const fun _ hx => Or.inl (hs.trans_le hx.1).ne'
  have hi : IntervalIntegrable (fun x : ℝ => ‖b‖*C*x^(-p)) volume s r :=
    (h₁.intervalIntegrable_of_Icc hr).const_mul _
  have h₂ : ∀ x ∈ Icc s r, relativeDensity k t (t+b) (γ x) ≤ 1 + ‖b‖*C*x^(-p) := by
    intro x hx
    have hx' := hs.trans_le hx.1
    apply (relative_density_bound hk b (hγ.regular hk hd hm hx').1).trans
    apply add_le_add_right
    rw [Real.rpow_neg hx'.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hx' _),
      div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h x hx.1) (norm_nonneg b)
  apply (hγ.trial_tail hk hd hQ hm hs hr (t+b)).trans
  apply (intervalIntegral.integral_mono_on hr
    ((hγ.continuous_relative hk hd hm hs (t+b) r).intervalIntegrable_of_Icc hr)
    ((intervalIntegrable_const (c := (1:ℝ))).add hi) h₂).trans
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,intervalIntegral.integral_const,
    smul_eq_mul,mul_one,intervalIntegral.integral_const_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (integral_power_tail hp hs hr)
    (mul_nonneg (norm_nonneg _) hC.le)) _

end HeunSpectralTrees.Geometry
