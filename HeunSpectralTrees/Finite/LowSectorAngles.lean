module

public import HeunSpectralTrees.Finite.LowSectorFrame

@[expose] public section

/-! # The chord angle in the closed admissible range -/

namespace HeunSpectralTrees.Finite.Low.Five

open LowRadial LowContact LowContact.Motion.Broken Set
open scoped Real ComplexConjugate

noncomputable section

variable {b : Bool} {i : Label} {q : ListOfLogs}

structure Closed (b : Bool) (i : Label) (q : ListOfLogs) : Prop where
  good : Good q
  less : ∀ j, LowRadial.gap q j < π
  pos : 0 < LowRadial.gap q i
  sum : limitSum b i q ≤ 1
  side : 1 ≤ project b i q

namespace Closed

variable (h : Closed b i q)

include h

theorem nonneg (j : Label) : 0 ≤ width b i q j :=
  div_nonneg (h.good.bounds _).1 Real.pi_pos.le

theorem under (j : Label) : width b i q j < 1 :=
  (div_lt_one Real.pi_pos).mpr (h.less _)

theorem ahead : 0 < width b i q 2 := by
  rw [width_two]
  exact div_pos h.pos Real.pi_pos

theorem negative : (site b i q 2 - site b i q 3).im < 0 := by
  rw [anchor,Complex.sub_im,Complex.one_im,sub_zero]
  exact (b_phase b i q).im_neg (neg_lt_neg (h.under _)) (neg_neg_of_pos h.ahead)

theorem reaches : 0 ≤ (site b i q 2 - site b i q 3).re := by
  rw [anchor,Complex.sub_re,Complex.one_re,site_project]
  exact sub_nonneg.mpr h.side

theorem quarter :
    -((site b i q 2 - site b i q 3).arg / π) ≤ 1/2 := by
  have ha := Complex.abs_arg_le_pi_div_two_iff.mpr h.reaches
  rw [← neg_div,div_le_iff₀ Real.pi_pos]
  linarith [(abs_le.mp ha).1]

theorem chord_ne : site b i q 2-site b i q 3 ≠ 0 :=
  sub_ne_zero.mpr ((site_injective b i h.good).ne (by decide))

def sector : Sector where
  A := site b i q 3
  B := site b i q 2
  X := site b i q 1
  Y := site b i q 0
  Z := site b i q 4
  x := width b i q 2 + width b i q 1
  y := width b i q 2 + width b i q 1 + width b i q 0
  d := width b i q 2
  u := width b i q 3
  γ := -((site b i q 2 - site b i q 3).arg / π)
  ha := base_phase b i q
  hb := b_phase b i q
  hx := x_phase b i q
  hy := y_phase b i q
  hz := z_phase b i q
  hc := by rw [neg_neg]; exact phase_arg h.chord_ne
  hd := h.ahead.le
  hdx := le_add_of_nonneg_right (h.nonneg _)
  hxy := le_add_of_nonneg_right (h.nonneg _)
  hsum := by have hm := h.sum; unfold limitSum at hm; linarith
  hu := h.under _
  gap := by linarith [width_sum b i q,h.under 4]
  hg := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (Complex.arg_neg_iff.mpr h.negative).le Real.pi_pos.le)
  hg' := h.quarter

theorem distinct : h.sector.distinct :=
  ⟨(site_injective b i h.good).ne (by decide : (2 : Label) ≠ 1),
    (site_injective b i h.good).ne (by decide : (2 : Label) ≠ 0),
    (site_injective b i h.good).ne (by decide : (1 : Label) ≠ 0)⟩

end Closed
end
end HeunSpectralTrees.Finite.Low.Five
