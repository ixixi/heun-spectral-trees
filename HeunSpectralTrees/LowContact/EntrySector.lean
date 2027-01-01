module

public import HeunSpectralTrees.Finite.LowClearPeriod
public import HeunSpectralTrees.LowContact.StockEvaluate
public import HeunSpectralTrees.LowContact.AtZero

@[expose] public section

/-! # The exchanged frame at a zero gap -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low Finite.Low.Five
variable {b : Bool} {i j : Pole} {q : Pole → ℂ}

structure ZeroGap (b : Bool) (i : Pole) (q : Pole → ℂ) : Prop where
  good : Good q
  less : ∀ j, LowRadial.gap q j < π
  tied : LowRadial.gap q i = 0
  side : 1 < project b i q
  sum : limitSum b i q < 1
  off : 0 < width b i q 1

namespace ZeroGap
variable (h : ZeroGap b i q)

include h

theorem zero : width b i q 2 = 0 := by rw [width_two,h.tied,zero_div]

theorem nonneg (j : Pole) : 0 ≤ width b i q j :=
  div_nonneg (h.good.bounds _).1 pi_pos.le

theorem under (j : Pole) : width b i q j < 1 := (div_lt_one pi_pos).mpr (h.less _)

theorem on_ray : Phase (site b i q 2) 0 := by simpa only [h.zero,neg_zero] using b_phase b i q

theorem ordered : ‖site b i q 3‖ < ‖site b i q 2‖ := by
  rw [← (base_phase b i q).re_eq,← h.on_ray.re_eq,anchor,Complex.one_re,site_project]
  exact h.side

def frame : Sector where
  A := site b i q 3
  B := site b i q 2
  X := site b i q 1
  Y := site b i q 0
  Z := site b i q 4
  x := width b i q 2 + width b i q 1
  y := width b i q 2 + width b i q 1 + width b i q 0
  d := width b i q 2
  u := width b i q 3
  γ := 0
  ha := base_phase b i q
  hb := b_phase b i q
  hx := x_phase b i q
  hy := y_phase b i q
  hz := z_phase b i q
  hc := by rw [neg_zero];exact h.on_ray.difference (base_phase b i q) h.ordered
  hd := h.nonneg _
  hdx := le_add_of_nonneg_right h.off.le
  hxy := le_add_of_nonneg_right (h.nonneg _)
  hsum := by have hm := h.sum; unfold limitSum at hm; linarith
  hu := h.under _
  gap := by linarith [width_sum b i q,h.under 4]
  hg := le_rfl
  hg' := by norm_num

theorem x_pos : 0 < h.frame.x := add_pos_of_nonneg_of_pos (h.nonneg _) h.off

theorem y_lt : h.frame.y < 1 := by linarith [h.x_pos,h.frame.hd,h.frame.hsum]

end ZeroGap

end Broken
end HeunSpectralTrees.LowContact.Motion
