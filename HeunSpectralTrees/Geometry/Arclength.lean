module

public import HeunSpectralTrees.Geometry.Subarc
import Mathlib.Tactic.Linarith

/-! # Sampling a competitor by cumulative weighted length -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set Polynomial MeasureTheory
open scoped Interval

variable {k : ℕ} {Q : Polynomial ℂ} {t z w : ℂ}

/-- The sampling is on the fixed interval [0,D], independent of the competitor.
Flat portions of its cumulative length do not need an inverse function. -/
theorem sample_competitor {u D : ℝ} (hu : u ∈ pathCosts k Q t z {w}) (hD : D ≤ u) :
    ∃ γ : Icc (0 : ℝ) D → ℂ,
      (∀ x, distanceTo k Q t z {γ x} ≤ x.val) ∧
      (∀ x, distanceTo k Q t (γ x) {w} ≤ u - x.val) ∧
      ∀ x y, x ≤ y → distanceTo k Q t (γ x) {γ y} ≤ y.val - x.val := by
  obtain ⟨L,v,hL,hv,hfin,hF,he⟩ := hu
  let f := speed k Q t z v
  let F := fun x : ℝ => ∫ r in (0 : ℝ)..x, f r
  have hw : position z v L = w := mem_singleton_iff.mp hfin
  change IntervalIntegrable f volume 0 L at hF
  change u = F L at he
  have hcont : ContinuousOn F (Icc 0 L) := by
    rw [← uIcc_of_le hL]
    exact intervalIntegral.continuousOn_primitive_interval' hF left_mem_uIcc
  have hcoord (x : Icc (0 : ℝ) D) : ∃ s ∈ Icc 0 L, F s = x.val := by
    apply intermediate_value_Icc hL hcont
    exact ⟨by simpa [F] using x.property.1, x.property.2.trans (hD.trans he.le)⟩
  choose s hs heq using hcoord
  have hmono : MonotoneOn F (Icc 0 L) := by
    intro a ha b hb hab
    have hfb : IntervalIntegrable f volume 0 b := hF.mono_set (by
      rw [uIcc_of_le hb.1, uIcc_of_le hL]
      exact Icc_subset_Icc le_rfl hb.2)
    exact intervalIntegral.integral_mono_interval le_rfl ha.1 hab
      (Filter.Eventually.of_forall fun x => mul_nonneg (density_nonneg k Q t (position z v x))
        (norm_nonneg (v x))) hfb
  have hsmono : Monotone s := by
    intro x y hxy
    rcases hxy.eq_or_lt with h | h
    · subst y
      exact le_rfl
    by_contra! hrev
    have h' := hmono (hs y) (hs x) hrev.le
    rw [heq, heq] at h'
    exact h.not_ge h'
  have hpiece (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
      distanceTo k Q t (position z v a) {position z v b} ≤ F b - F a := by
    have hfa : IntervalIntegrable f volume 0 a := hF.mono_set (by
      rw [uIcc_of_le ha, uIcc_of_le hL]
      exact Icc_subset_Icc le_rfl (hab.trans hb))
    have hfab : IntervalIntegrable f volume a b := hF.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hL]
      exact Icc_subset_Icc ha hb)
    unfold F
    rw [← intervalIntegral.integral_add_adjacent_intervals hfa hfab, add_sub_cancel_left]
    exact distanceTo_le k Q t (subarc_cost hv hF ha hab hb)
  refine ⟨fun x => position z v (s x), fun x => ?_, fun x => ?_, fun x y h => ?_⟩
  · have h := hpiece 0 (s x) le_rfl (hs x).1 (hs x).2
    rw [position_zero, heq, show F 0 = 0 by simp [F], sub_zero] at h
    exact h
  · have h := hpiece (s x) L (hs x).1 (hs x).2 le_rfl
    rw [hw, heq, ← he] at h
    exact h
  · have h' := hpiece (s x) (s y) (hs x).1 (hsmono h) (hs y).2
    rw [heq, heq] at h'
    exact h'

end HeunSpectralTrees.Geometry
