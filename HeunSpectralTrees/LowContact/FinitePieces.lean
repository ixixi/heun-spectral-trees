module
public import HeunSpectralTrees.LowContact.Comparison
import Mathlib.Tactic.Linarith

/-! # The fundamental theorem across finitely many seams -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set Metric Filter
open scoped Topology


open MeasureTheory
open scoped Interval

variable {W : ℝ → ℂ} {f : ℝ → ℂ} {a b : ℝ} {S : Set ℝ}

theorem integral_split (hS : S.Finite) (hab : a ≤ b)
    (hc : ContinuousOn W (Icc a b)) (hi : IntervalIntegrable f volume a b)
    (hd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt W (f t) t) :
    ∫ t in a..b, f t = W b-W a := by
  induction S, hS using Set.Finite.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc (fun t ht => hd t ht (by simp)) hi
  | @insert s S _ _ ih =>
    by_cases hs : s ∈ Ioo a b
    · have h₀ : IntervalIntegrable f volume a s := hi.mono_set (by
        rw [uIcc_of_le hab,uIcc_of_le hs.1.le]
        exact Icc_subset_Icc_right hs.2.le)
      have h₁ : IntervalIntegrable f volume s b := hi.mono_set (by
        rw [uIcc_of_le hab,uIcc_of_le hs.2.le]
        exact Icc_subset_Icc_left hs.1.le)
      have he₀ := ih hs.1.le (hc.mono (Icc_subset_Icc_right hs.2.le)) h₀
        (fun t ht h => hd t ⟨ht.1,ht.2.trans hs.2⟩ (by simp [ht.2.ne,h]))
      have he₁ := ih hs.2.le (hc.mono (Icc_subset_Icc_left hs.1.le)) h₁
        (fun t ht h => hd t ⟨hs.1.trans ht.1,ht.2⟩ (by simp [ht.1.ne',h]))
      rw [← intervalIntegral.integral_add_adjacent_intervals h₀ h₁,he₀,he₁]
      ring
    apply ih hab hc hi
    intro t ht h
    exact hd t ht (by simp [show t ≠ s from fun h => hs (h ▸ ht),h])

theorem increment_split (hS : S.Finite) (ha : a ∈ unit) (hb : b ∈ unit)
    (hc : ContinuousOn W (uIcc a b)) (hi : IntervalIntegrable f volume 0 1)
    (hd : ∀ t ∈ Ioo (min a b) (max a b), t ∉ S → HasDerivAt W (f t) t) :
    (∫ t in (0:ℝ)..b, f t) - (∫ t in (0:ℝ)..a, f t) = W b-W a := by
  have h (x y : ℝ) (hx : x ∈ unit) (hy : y ∈ unit) : IntervalIntegrable f volume x y :=
    hi.mono_set (by rw [uIcc_of_le zero_le_one];exact uIcc_subset_Icc hx hy)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h 0 a ⟨le_rfl,zero_le_one⟩ ha) (h a b ha hb),add_sub_cancel_left]
  rcases le_total a b with he|he
  · rw [uIcc_of_le he] at hc
    rw [min_eq_left he,max_eq_right he] at hd
    exact integral_split hS he hc (h a b ha hb) hd
  rw [uIcc_of_ge he] at hc
  rw [min_eq_right he,max_eq_left he] at hd
  rw [intervalIntegral.integral_symm,integral_split hS he hc (h b a hb ha) hd,neg_sub]

end HeunSpectralTrees.LowContact.Motion
