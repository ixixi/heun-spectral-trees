module

public import HeunSpectralTrees.Finite.LowClearPeriod
public import HeunSpectralTrees.LowContact.TripleInside

@[expose] public section

/-! # Reduction of the fourth-order crossing to the two collinear pairs -/

namespace HeunSpectralTrees.Finite.Low.Five

open LowRadial LowContact LowContact.Motion LowContact.Motion.Broken Set Complex MeasureTheory
open scoped Real ComplexConjugate

noncomputable section
variable {b : Bool} {i : Label} {q : ListOfLogs}

namespace Closed

theorem no_triple (h : Closed b i q) (hp : Prescribed (some (b,i)) q) :
    h.sector.d < h.sector.y := by
  change width b i q 2 < width b i q 2 + width b i q 1 + width b i q 0
  rcases not_both h.good h.less hp with hh|hh
  · exact lt_add_of_le_of_pos (le_add_of_nonneg_right (h.nonneg _)) hh
  exact lt_add_of_lt_of_nonneg (lt_add_of_pos_right _ hh) (h.nonneg _)

theorem strict_chord (h : Closed b i q) (hg : h.sector.γ < 1/2) :
    1 < project b i q := by
  apply h.side.lt_of_ne
  intro he
  have hm : (site b i q 2-site b i q 3).re = 0 := by
    rw [anchor,Complex.sub_re,Complex.one_re,site_project,← he,sub_self]
  have hz := arg_eq_neg_pi_div_two_iff.mpr ⟨hm,h.negative⟩
  change -((site b i q 2 - site b i q 3).arg / π) < 1/2 at hg
  rw [hz,← neg_div,neg_neg,div_lt_iff₀ Real.pi_pos] at hg
  linarith

theorem all_separate (h : Closed b i q) (hx : h.sector.d < h.sector.x)
    (hy : h.sector.x < h.sector.y) : ∀ j, 0 < LowRadial.gap q j := by
  have surj : ∀ (b : Bool) (i j : Label), ∃ r : Label, edge b i r = j := by decide +kernel
  intro j
  obtain ⟨r,rfl⟩ := surj b i j
  suffices hw : 0 < width b i q r from (div_pos_iff_of_pos_right Real.pi_pos).mp hw
  have hc : 0 < width b i q 3 := h.sector.pos_u
  have hm := h.sum
  unfold limitSum at hm
  change width b i q 2 < width b i q 2 + width b i q 1 at hx
  change width b i q 2 + width b i q 1 < width b i q 2 + width b i q 1 + width b i q 0 at hy
  fin_cases r
  · change 0 < width b i q 0; linarith only [hy]
  · change 0 < width b i q 1; linarith only [hx]
  · exact h.ahead
  · exact hc
  change 0 < width b i q 4
  linarith [width_sum b i q,h.under 3,h.ahead]

theorem strict_sum (h : Closed b i q)
    (hs : h.sector.x+h.sector.y+h.sector.d < 1) : limitSum b i q < 1 := by
  simp only [sector] at hs
  unfold limitSum
  linarith

end Closed
end
end HeunSpectralTrees.Finite.Low.Five
