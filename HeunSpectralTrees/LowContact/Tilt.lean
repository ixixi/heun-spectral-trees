module
public import HeunSpectralTrees.LowContact.Oblique
public import HeunSpectralTrees.LowContact.Integrals
import Mathlib.Tactic.Linarith

/-! # The two positive jumps required at the second contact -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector

variable (s : Sector)

def factorYX := trio (-s.x) s.A s.B s.Z
def factorXB := trio (-s.x) s.A s.Y s.Z

def smallY := prefixW 4 ‖s.Y‖ ‖s.X‖ s.factorYX
def largeX := s.smallY + tailW 4 ‖s.Y‖ ‖s.X‖ 1 s.factorYX

def smallX := prefixW 4 ‖s.X‖ ‖s.B‖ s.factorXB
def largeB := s.smallX + tailW 4 ‖s.X‖ ‖s.B‖ 1 s.factorXB

def firstX := prefixW 4 ‖s.X‖ ‖s.Y‖ s.factorYX
def lastY := s.firstX + tailW 4 ‖s.X‖ ‖s.Y‖ (-1) s.factorYX

theorem apart_A (hx : 0 < s.x) : Separate (turn (-s.x)) s.A :=
  (phase_turn _).separate s.ha (by linarith [s.x_le]) (by linarith) (by linarith)

theorem factors_YX {b : ℝ} (hd : s.d < s.x) :
    OnRay 4 b s.factorYX (fun p => s.commonYX (p*turn (-s.x))) := by
  have hx := s.x_le
  have hd' := s.hd
  have hu := s.pos_u
  have hu' := s.hu
  exact ((on_slanted s.ha (by linarith) (by linarith)).mul
    (on_slanted s.hb (by linarith) (by linarith))).mul
    (on_slanted s.hz (by linarith) (by linarith))

theorem factors_XB {b : ℝ} (hx : 0 < s.x) (hy : s.x < s.y) :
    OnRay 4 b s.factorXB (fun p => s.commonXB (p*turn (-s.x))) := by
  have hx' := s.x_le
  have hy' := s.y_le
  have hu := s.pos_u
  have hu' := s.hu
  exact ((on_slanted s.ha (by linarith) (by linarith)).mul
    (on_slanted s.hy.plus_two (by linarith) (by linarith))).mul
    (on_slanted s.hz (by linarith) (by linarith))

theorem jump_YX (hd : s.d < s.x) (hn : ‖s.Y‖ < ‖s.X‖)
    (h : Phase (s.largeX/s.smallY) (2/4)) : ∃ a, Nonempty (s.YX a) := by
  obtain ⟨a,e,j,hz,hw⟩ := oblique_jump (θ := -s.x) (f := s.commonYX)
    (norm_pos_iff.mpr s.hy.1) hn (s.factors_YX hd)
    (trio_width (s.apart_A (s.hd.trans_lt hd)) s.hb.1 s.hz.1) (.inl rfl)
  have he := j.difference (d := 2) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hz,hw];exact h)
  have ht : e=a+2 := by linarith
  subst e
  exact ⟨a,⟨j⟩⟩

theorem jump_XB {β : ℝ} (hx : 0 < s.x) (hy : s.x < s.y) (hn : ‖s.X‖ < ‖s.B‖)
    (hb : 0 < β) (hb' : β < 1) (h : Phase (s.largeB/s.smallX) ((2+β)/4)) :
    ∃ a, Nonempty (s.XB a β) := by
  obtain ⟨a,e,j,hz,hw⟩ := oblique_jump (θ := -s.x) (f := s.commonXB)
    (norm_pos_iff.mpr s.hx.1) hn (s.factors_XB hx hy)
    (trio_width (s.apart_A hx) s.hy.1 s.hz.1) (.inl rfl)
  have he := j.difference (d := 2+β) (by norm_num) (by linarith) (by linarith)
    (by rw [hz,hw];exact h)
  have ht : e=a+2+β := by linarith
  subst e
  exact ⟨a,⟨j⟩⟩

end HeunSpectralTrees.LowContact.Sector
