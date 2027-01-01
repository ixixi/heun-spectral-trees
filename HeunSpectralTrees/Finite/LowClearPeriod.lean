module

public import HeunSpectralTrees.Finite.LowStraight

@[expose] public section

/-! # Three compulsory unblocked rays and the unblocked case of the fourth -/

namespace HeunSpectralTrees.Finite.Low.Five.Closed

open LowRadial LowContact LowContact.Motion LowContact.Motion.Broken Set Complex MeasureTheory
open scoped Real ComplexConjugate

noncomputable section

variable {b : Bool} {i : Label} {q : ListOfLogs} (h : Closed b i q)
include h

theorem value_A : value b i q 3 = h.sector.periodA := by
  let s := h.sector
  have hd : 0 < s.d := h.ahead
  have hx := s.hdx
  have hy := s.hxy
  have hu := s.pos_u
  have hz := s.hu
  have hw := s.y_le
  refine value_clear (b := b) (i := i) h.good 3 2 1 0 4 (by decide +kernel) ?_ ?_ ?_ ?_
  · exact separated s.ha s.hb (by linarith) (by linarith) (by linarith)
  · exact separated s.ha s.hx (by linarith) (by linarith) (by linarith)
  · exact separated s.ha s.hy (by linarith) (by linarith) (by linarith)
  exact separated s.ha s.hz (by linarith) (by linarith) (by linarith)

theorem value_Z : value b i q 4 = h.sector.periodZ := by
  let s := h.sector
  have hd : 0 < s.d := h.ahead
  have hx := s.hdx
  have hy := s.hxy
  have hu := s.pos_u
  have hz := s.hu
  have hw := s.y_le
  refine value_clear (b := b) (i := i) h.good 4 3 2 1 0 (by decide +kernel) ?_ ?_ ?_ ?_
  · exact separated s.hz s.ha (by linarith) (by linarith) (by linarith)
  · exact separated s.hz s.hb (by linarith) (by linarith) (by linarith)
  · exact separated s.hz s.hx (by linarith) (by linarith) (by linarith)
  · exact separated s.hz s.hy (by linarith) (by linarith) (by linarith)

theorem value_Y (ht : h.sector.x < h.sector.y) : value b i q 0 = h.sector.periodY := by
  let s := h.sector
  have hd : 0 < s.d := h.ahead
  have hx := s.hdx
  have hy := s.hxy
  have hu := s.pos_u
  have hz := s.hu
  have hw := s.y_le
  change s.x < s.y at ht
  refine value_clear (b := b) (i := i) h.good 0 3 1 2 4 (by decide +kernel) ?_ ?_ ?_ ?_
  · exact separated s.hy s.ha (by linarith) (by linarith) (by linarith)
  · exact separated s.hy s.hx (by linarith) (by linarith) (by linarith)
  · exact separated s.hy s.hb (by linarith) (by linarith) (by linarith)
  · exact separated s.hy s.hz (by linarith) (by linarith) (by linarith)

theorem value_B (ht : h.sector.d < h.sector.y)
    (hh : ¬ (h.sector.x = h.sector.d ∧ ‖h.sector.X‖ < ‖h.sector.B‖)) :
    value b i q 2 = h.sector.periodB := by
  let s := h.sector
  have hd : 0 < s.d := h.ahead
  have hx := s.hdx
  have hy := s.hxy
  have hu := s.pos_u
  have hz := s.hu
  have hw := s.y_le
  change s.d < s.y at ht
  refine value_clear (b := b) (i := i) h.good 2 3 1 0 4 (by decide +kernel) ?_ ?_ ?_ ?_
  · exact separated s.hb s.ha (by linarith) (by linarith) (by linarith)
  · rcases hx.eq_or_lt with he|he
    · exact Or.inr (le_of_not_gt (fun hw => hh ⟨he.symm, hw⟩))
    exact separated s.hb s.hx (by linarith) (by linarith) (by linarith)
  · exact separated s.hb s.hy (by linarith) (by linarith) (by linarith)
  · exact separated s.hb s.hz (by linarith) (by linarith) (by linarith)

end
end HeunSpectralTrees.Finite.Low.Five.Closed
