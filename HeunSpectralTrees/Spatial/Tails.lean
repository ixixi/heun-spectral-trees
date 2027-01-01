module

public import HeunSpectralTrees.Spatial.Denominator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! # The upper tail in the cutoff variable -/

namespace HeunSpectralTrees.Spatial

open Set MeasureTheory
open HeunSpectralTrees.Finite.High

noncomputable section

def tail (k : ℕ) (e w : ℝ) := ∫ t in w..((k:ℝ)+1), density k e t

variable {k : ℕ} {e x y : ℝ}

theorem scale_nonneg (h : x ≤ (k:ℝ)+1) : 0 ≤ tailScale k x := by
  unfold tailScale invN
  rw [sub_nonneg, ← mul_div_assoc, mul_one, div_le_one (by positivity)]
  exact h

theorem scale_pos (h : x < (k:ℝ)+1) : 0 < tailScale k x := by
  unfold tailScale invN
  rw [sub_pos, ← mul_div_assoc, mul_one, div_lt_one (by positivity)]
  exact h

theorem scale_le_one (k : ℕ) (h : 0 ≤ x) : tailScale k x ≤ 1 :=
  sub_le_self _ (mul_nonneg h (by unfold invN; positivity))

theorem tent_nonneg (h : x ∈ Icc 0 ((k:ℝ)+1)) : 0 ≤ tent k x :=
  le_min h.1 (mul_nonneg (by unfold P; positivity) (scale_nonneg h.2))

theorem density_nonneg (he : 0 ≤ e) (h : x ∈ Icc 0 ((k:ℝ)+1)) :
    0 ≤ density k e x :=
  div_nonneg (tent_nonneg h) (qStar_pos k he h.1).le

theorem density_continuous (k : ℕ) (he : 0 ≤ e) :
    ContinuousOn (density k e) (Ici 0) := by
  have hc : Continuous (tent k) := by unfold tent tailScale; fun_prop
  have hq : Continuous (qStar k e) := by unfold qStar; fun_prop
  exact hc.continuousOn.div hq.continuousOn (fun _ h => (qStar_pos k he h).ne')

theorem density_integrable (k : ℕ) (he : 0 ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntervalIntegrable (density k e) volume x y :=
  ((density_continuous k he).mono
    (show uIcc x y ⊆ Ici (0:ℝ) from fun _ h => (le_min hx hy).trans h.1)).intervalIntegrable

theorem tail_end (k : ℕ) (e : ℝ) : tail k e ((k:ℝ)+1) = 0 := by
  simp [tail]

theorem tail_nonneg (he : 0 ≤ e) (hx : x ∈ Icc 0 ((k:ℝ)+1)) : 0 ≤ tail k e x :=
  intervalIntegral.integral_nonneg hx.2 (fun _ h => density_nonneg he ⟨hx.1.trans h.1,h.2⟩)

theorem tail_split (k : ℕ) (he : 0 ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ t in x..y, density k e t) + tail k e y = tail k e x :=
  intervalIntegral.integral_add_adjacent_intervals (density_integrable k he hx hy)
    (density_integrable k he hy (by positivity))

theorem tail_anti (he : 0 ≤ e) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ (k:ℝ)+1) :
    tail k e y ≤ tail k e x := by
  have h := intervalIntegral.integral_nonneg (μ := volume) (f := density k e) hxy
    (fun _ h => density_nonneg he ⟨hx.trans h.1,h.2.trans hy⟩)
  linarith only [h, tail_split k he hx (hx.trans hxy)]

end
end HeunSpectralTrees.Spatial
