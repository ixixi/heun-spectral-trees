module
public import HeunSpectralTrees.LowContact.Applied
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Selecting lifts from an interval of length less than a full turn -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real MeasureTheory

theorem single_turn {z : ℂ} {a b : ℝ} (h : Phase z (a/4)) (h' : Phase z (b/4))
    (hl : -8 < a-b) (hu : a-b < 8) : a=b := by
  by_contra e
  have ht := h.separate h' (by linarith) (by linarith) (by intro he; apply e; linarith)
  exact ht (by rw [div_self h.1];simp)

theorem principal_lift {W : ℂ} (h : W ≠ 0) (θ : ℝ) :
    Phase W ((5*θ+liftError 4 θ W)/4) := by
  let f := (4+1)*θ/4
  have hp := phase_mul (phase_arg (div_ne_zero h (turn_ne f))) (phase_turn f)
  rw [div_mul_cancel₀ _ (turn_ne _)] at hp
  rw [show (5*θ+liftError 4 θ W)/4 = ((W/turn f).arg/π+f) by
    unfold f liftError;ring]
  exact hp

theorem negative_rotation {z w : ℂ} {a r : ℝ} (h : Phase z a) (hr : 0 < r)
    (e : w = -(r*z)) : Phase w (a+1) := by
  have hp := phase_mul (h.scale hr) (phase_turn 1)
  rwa [turn_one,mul_neg_one,← e] at hp

theorem delta_abs (z : ℂ) : -1 ≤ delta z ∧ delta z ≤ 1 := by
  unfold delta
  rw [le_div_iff₀ pi_pos,div_le_iff₀ pi_pos]
  constructor <;> linarith [Complex.neg_pi_lt_arg (1-z),Complex.arg_le_pi (1-z)]

namespace Sector
variable (s : Sector)

def periodA := ∫ t, fourDensity s.A 0 s.B s.X s.Y s.Z t ∂pieceMeasure
def periodZ := ∫ t, fourDensity s.Z s.u s.A s.B s.X s.Y t ∂pieceMeasure
def periodY := ∫ t, fourDensity s.Y (-s.y) s.A s.X s.B s.Z t ∂pieceMeasure

theorem phase_A (ha : s.periodA ≠ 0) : Phase s.periodA (s.EA/4) := by
  have h := principal_lift ha 0
  rw [mul_zero,zero_add] at h
  exact h

theorem EA_range (hd : 0 < s.d) : -(1-s.u) ≤ s.EA ∧ s.EA ≤ 3-s.x-s.y-s.d := by
  have hm := s.mean_A hd
  have h₁ := s.hdx
  have h₂ := s.hxy
  have h₃ := s.y_le
  have h₄ := s.pos_u
  have h₅ := s.hu
  constructor
  · apply hm.lower
    rintro _ ⟨p,hp,_,rfl⟩
    obtain ⟨hb,hx,hy⟩ := s.radial_nonneg hp hd
    have hz := ((hp.div s.hz).delta_neg (by linarith) (by linarith)).1
    unfold radialA δ at *
    linarith
  · apply hm.upper
    rintro _ ⟨p,hp,_,rfl⟩
    have hb := ((hp.div s.hb).delta_back (by linarith) (by linarith)).2
    have hx := ((hp.div s.hx).delta_back (by linarith) (by linarith)).2
    have hy := ((hp.div s.hy).delta_back (by linarith) (by linarith)).2
    have hz := ((hp.div s.hz).delta_neg (by linarith) (by linarith)).2
    unfold radialA δ
    linarith

theorem behind_Z {p X : ℂ} {x : ℝ} (hp : Phase p s.u) (hx : Phase X (-x))
    (hl : 0 ≤ x) (hu : x ≤ 1) : -s.u ≤ δ X p := by
  have h₁ := s.pos_u
  have h₂ := s.hu
  unfold δ
  rcases le_or_gt (s.u+x) 1 with h|h
  · linarith [((hp.div hx).delta_back (by linarith) (by linarith)).1]
  · linarith [((hp.div hx).minus_two.delta_neg (by linarith) (by linarith)).1]

theorem EZ_range : -3*s.u ≤ s.EZ ∧ s.EZ ≤ 4 := by
  have hd := s.hd
  have hy := s.y_le
  have hx := s.hxy
  have h₁ := s.hdx
  constructor
  · apply s.mean_Z.lower
    rintro _ ⟨p,hp,_,rfl⟩
    have ha := ((hp.div s.ha).delta_pos (by linarith [s.pos_u]) (by linarith [s.hu])).1
    have hb := s.behind_Z hp s.hb hd (by linarith)
    have hv := s.behind_Z hp s.hx (by linarith) (by linarith)
    have ht := s.behind_Z hp s.hy (by linarith) hy
    unfold radialZ δ at *
    linarith
  · apply s.mean_Z.upper
    rintro _ ⟨p,_,_,rfl⟩
    unfold radialZ δ
    linarith [(delta_abs (p/s.A)).2,(delta_abs (p/s.B)).2,
      (delta_abs (p/s.X)).2,(delta_abs (p/s.Y)).2]

theorem Z_relation {r : ℝ} (hd : 0 < s.d) (ha : s.periodA ≠ 0) (hr : 0 < r)
    (hz : s.periodZ = -(r*s.periodA)) : s.EZ = s.EA+4-5*s.u := by
  have h₁ := negative_rotation (s.phase_A ha) hr hz
  rw [show s.EA/4+1 = (s.EA+4)/4 by ring] at h₁
  have h₂ : Phase s.periodZ ((5*s.u+s.EZ)/4) := principal_lift h₁.1 s.u
  have h₃ := s.EA_range hd
  have h₄ := s.EZ_range
  have ht := single_turn h₂ h₁ (by linarith [s.hdx,s.hxy,s.pos_u]) (by linarith [s.hu])
  linarith

end Sector
end HeunSpectralTrees.LowContact
