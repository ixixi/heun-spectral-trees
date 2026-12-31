module
public import HeunSpectralTrees.LowContact.OverX
public import HeunSpectralTrees.LowContact.AtZero
import Mathlib.Tactic.Linarith

/-! # Persistence of the exchanged order from the actual radial periods -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector
open Real
open scoped Classical

variable (s : Sector) {C : ℂ} {a b m n z : ℝ}

/-- The positive bypass of X occurs only when X is on the open ray to B. -/
def valueB :=
  if s.x=s.d ∧ ‖s.X‖ < ‖s.B‖ then s.wx*s.largeB else s.periodB

theorem chord_difference (hd : 0 < s.d) (he : s.distinct) (hy : s.d < s.y) :
    s.periodD=s.valueB-s.periodA := by
  unfold valueB
  split
  · rename_i h
    exact s.split_difference hd he h.1 (by linarith [h.1]) h.2
  · rename_i h
    apply s.radial_difference hd he hy
    intro e
    have hn := s.hb.unequal (show Phase s.X (-s.d) by rw [← e];exact s.hx) he.1
    exact lt_of_le_of_ne (not_lt.mp (fun ht => h ⟨e,ht⟩)) hn

theorem persist (hd : 0 < s.d) (he : s.distinct) (hy : s.d < s.y)
    (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) (hz : 0 < z)
    (hA : s.periodA=C*a) (hB : s.valueB=C*(b+(1+Complex.I)*a)) (hZ : s.periodZ= -(C*z))
    (hX : s.x=s.d → ‖s.X‖ < ‖s.B‖ → s.wx*s.smallX= -Complex.I*C*m)
    (hY : s.x=s.d → s.periodY= -(C*n)) (hYX : s.y=s.x → s.alignmentYX C m n) :
    s.d < s.x ∧ s.x < s.y ∧ s.x+s.y+s.d < 1 ∧ s.γ < 1/2 := by
  have hD : s.periodD=C*(b+Complex.I*a) := by rw [s.chord_difference hd he hy,hB,hA];ring
  have hx : s.d < s.x := by
    refine lt_of_le_of_ne s.hdx fun e => ?_
    apply s.second_XB e.symm hd (by linarith) he.1 he.2.1 hc ha hb hm hn hz hA hD (hY e.symm) hZ
    intro h
    exact ⟨hX e.symm h,by rwa [valueB,ite_eq_left ⟨e.symm,h⟩] at hB⟩
  refine ⟨hx,lt_of_le_of_ne s.hxy fun e => ?_,s.strict_periods hd he.1 he.2.1 hc ha hb hz hA hZ hD⟩
  exact s.second_YX e.symm hd hx he.2.2.symm he.1 he.2.1 hc ha hb hm hn hA hD (hYX e.symm)

/-- The three sorted radii, with the allowed one-sided steps. -/
def triplePeriods (C : ℂ) (a b m n : ℝ) :=
  ∃ r t w c₁ c₂ c₃ : ℝ, 0 < r ∧ r < t ∧ t < w ∧ |c₁| ≤ 1 ∧ |c₂| ≤ 1 ∧ |c₃| ≤ 2 ∧
    let arm := ThreeArms r t w c₁ c₂ c₃ (s.Z/turn (-s.x)) (s.A/turn (-s.x))
    let D := C/s.wx
    arm (-Complex.I*D*m) ∧ arm (-D*n) ∧ arm (D*(b+(1+Complex.I)*a))

theorem no_triple (hd : 0 < s.d) (hy : s.y=s.d)
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n)
    (ht : s.triplePeriods C a b m n) : False := by
  obtain ⟨r,t,w,c₁,c₂,c₃,hr,ht,hw,h₁,h₂,h₃,hX,hY,hB⟩ := ht
  have hu := s.hu
  have hv := s.gap
  have hx := s.hdx
  have hxy := s.hxy
  have hv' := s.x_le
  have hZ : Phase (s.Z/turn (-s.x)) (-(2-s.u-s.x)) := by
    rw [show -(2-s.u-s.x) = s.u- -s.x-2 by ring]
    exact (s.hz.div (phase_turn _)).minus_two
  exact triple_after hr ht hw hZ (s.ha.div (phase_turn _)) (by linarith) (by linarith)
    (by linarith) (by linarith) h₁ h₂ h₃ hm hn ha hb hX hY hB

end HeunSpectralTrees.LowContact.Sector
