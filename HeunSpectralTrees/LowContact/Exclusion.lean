module
public import HeunSpectralTrees.LowContact.Tail
import Mathlib.Tactic.Linarith

/-! # Ruling out the last possible double contact -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector

variable (s : Sector)

def onY (r : ℝ) := ∃ p, Phase p (-s.y) ∧ ‖p‖ ≤ ‖s.Y‖ ∧
  r = δ s.A p+δ s.X p+δ s.B p+δ s.Z p

theorem Y_bound {e : ℝ} {q : ℂ} (hq : Phase q (-s.x)) (hq' : ‖q‖ ≤ ‖s.B‖)
    (hx : s.x = s.d) (hd : 0 < s.x) (hy : s.x < s.y)
    (he : Bounds s.onY (e-4+5*s.y)) : δ s.Y q ≤ e-1+2*s.y+2*s.x := by
  have hu := s.hu
  have hg := s.gap
  have hy' : s.y < 1 := by linarith [s.hsum]
  have hb : Phase s.B (-s.x) := by rw [hx];exact s.hb
  have h : -(1-s.y)-2*(1-s.y+s.x)+δ s.Y q ≤ e-4+5*s.y := by
    apply he.lower
    rintro _ ⟨p,hp,hp',rfl⟩
    have hA := ((hp.div s.ha).delta_neg (by linarith) (by linarith)).1
    have hX := ((hp.div s.hx).delta_neg (by linarith) (by linarith)).1
    have hB := reciprocal_points hp hq s.hy hb hp' hq' (by linarith) (by linarith)
    have hZ := ((hp.div s.hz).plus_two.delta_pos (by linarith) (by linarith)).1
    unfold δ at *
    linarith
  linarith

theorem Z_bound {e : ℝ} {q : ℂ} (hq : Phase q (-s.x)) (hq' : ‖q‖ ≤ ‖s.B‖)
    (hx : s.x = s.d) (hg : 1 < s.u+s.x)
    (he : Bounds s.onZ (e+4-5*s.u)) : δ s.Z q ≤ e+1-2*s.u+2*s.x+s.y := by
  have h₁ := s.hu
  have h₂ := s.gap
  have h₃ := s.y_le
  have h₄ := s.x_le
  have hb : Phase s.B (-s.x) := by rw [hx];exact s.hb
  have h : -2*(s.u+s.x-1)-(s.u+s.y-1)+δ s.Z q ≤ e+4-5*s.u := by
    apply he.lower
    rintro _ ⟨p,hp,hp',rfl⟩
    have hA := ((hp.div s.ha).delta_pos (by linarith) (by linarith)).1
    have hX := ((hp.div s.hx).minus_two.delta_neg (by linarith) (by linarith)).1
    have hY := ((hp.div s.hy).minus_two.delta_neg (by linarith) (by linarith)).1
    have hB := reciprocal_points hp hq.plus_two s.hz hb.plus_two hp' hq' (by linarith) (by linarith)
    unfold radialZ δ at *
    linarith
  linarith

theorem no_X_before_B {e h a β : ℝ} (hx : s.x = s.d) (hd : 0 < s.d)
    (hy : s.x < s.y) (hh : 0 < h) (hb : 0 < β)
    (hstep : s.XB a β) (hY : Bounds s.onY (e-4+5*s.y))
    (hZ : Bounds s.onZ (e+4-5*s.u)) (hC : Bounds s.onChord (e+h)) : False := by
  obtain ⟨hg,q,hq,hq',hq''⟩ := s.tailpoint hstep hb (by linarith) hy
  have hy' : s.y < 1 := by linarith [s.hsum]
  have hs := s.short hy' hC
  rw [max_eq_right (by linarith : 0 ≤ s.u+s.d-1)] at hs
  have h₁ := s.Y_bound hq hq' hx (by linarith) hy hY
  have h₂ := s.Z_bound hq hq' hx hg hZ
  linarith

end HeunSpectralTrees.LowContact.Sector
