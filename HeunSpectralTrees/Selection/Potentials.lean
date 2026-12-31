module

public import HeunSpectralTrees.Selection.Ratios
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The normalized logarithm and adjacent derivative limits

Only the off-root representatives of the potentials are used in these
identities, so no conclusion at an atom is drawn from the value of log at zero.
-/

@[expose] public noncomputable section

open Polynomial Filter Topology

namespace HeunSpectralTrees.Selection

/-- The off-root representative of the potential of the normalized roots. -/
def zeroLog (S : ℂ[X]) (z : ℂ) : ℝ :=
  (S.roots.map fun x ↦ Real.log ‖z-x‖).sum / S.natDegree

private theorem log_prod (m : Multiset ℂ) (z : ℂ)
    (h : (m.map (z - ·)).prod ≠ 0) :
    Real.log ‖(m.map (z - ·)).prod‖ = (m.map fun x ↦ Real.log ‖z-x‖).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons x m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_ne_zero_iff] at h
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Real.log_mul
      (norm_ne_zero_iff.mpr h.1) (norm_ne_zero_iff.mpr h.2), ih h.2,
      Multiset.map_cons, Multiset.sum_cons]

theorem log_eval_div_leadingCoeff {S : ℂ[X]} {z : ℂ} (hd : 0 < S.natDegree)
    (hz : S.eval z ≠ 0) :
    Real.log ‖S.eval z / S.leadingCoeff‖ = (S.natDegree : ℝ) * zeroLog S z := by
  have hm := (IsAlgClosed.splits S).eval_eq_prod_roots z
  rw [hm] at hz
  have h := mul_ne_zero_iff.mp hz
  rw [hm, mul_div_cancel_left₀ _ h.1, log_prod _ _ h.2, zeroLog,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]

theorem normalized_log_ratio {S : ℂ[X]} {z : ℂ} (hd : 1 < S.natDegree)
    (hz : S.eval z ≠ 0) (hz' : S.derivative.eval z ≠ 0) :
    Real.log ‖zeroTransform S z‖ =
      ((S.natDegree : ℝ) - 1) * zeroLog S.derivative z - (S.natDegree : ℝ) * zeroLog S z := by
  have hder : 0 < S.derivative.natDegree := by rw [natDegree_derivative]; omega
  have hc : S.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hd)
  have hcd : S.derivative.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro h; simp [h] at hder)
  have hn : (S.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : zeroTransform S z = (S.derivative.eval z / S.derivative.leadingCoeff) /
      (S.eval z / S.leadingCoeff) := by
    rw [zeroTransform, ← (IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero hz,
        leadingCoeff_derivative]
    field_simp
  rw [h, norm_div, Real.log_div (norm_ne_zero_iff.mpr (div_ne_zero hz' hcd))
    (norm_ne_zero_iff.mpr (div_ne_zero hz hc)), log_eval_div_leadingCoeff hder hz',
    log_eval_div_leadingCoeff (by omega) hz, natDegree_derivative,
    Nat.cast_sub (show 1 ≤ S.natDegree by omega), Nat.cast_one]

/-- Equality at a fixed point of two successive limits. No potential equality
is assumed, and the Cauchy transform only needs to have a nonzero limit here. -/
theorem adjacent_log_limits {S : ℕ → ℂ[X]} {z c : ℂ} {u v : ℝ}
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (hz : ∀ᶠ i in atTop, (S i).eval z ≠ 0 ∧ (S i).derivative.eval z ≠ 0)
    (hc : Tendsto (fun i ↦ zeroTransform (S i) z) atTop (𝓝 c)) (hc₀ : c ≠ 0)
    (hu : Tendsto (fun i ↦ zeroLog (S i) z) atTop (𝓝 u))
    (hv : Tendsto (fun i ↦ zeroLog (S i).derivative z) atTop (𝓝 v)) :
    v = u := by
  have hn : Tendsto (fun i ↦ ((S i).natDegree : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hr := ((hc.norm.log (norm_ne_zero_iff.mpr hc₀)).add hv).div_atTop hn
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique_of_eventuallyEq (hv.sub hu) hr ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 1), hz] with i hi hzi
  have h₀ : ((S i).natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [normalized_log_ratio hi hzi.1 hzi.2, eq_div_iff h₀]
  ring

end HeunSpectralTrees.Selection
