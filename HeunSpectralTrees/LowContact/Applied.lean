module
public import HeunSpectralTrees.LowContact.Exclusion
public import HeunSpectralTrees.LowContact.Convergence
public import HeunSpectralTrees.LowContact.ChordMean
import Mathlib.Tactic.Linarith

/-! # Applying the sector inequalities to the actual radial periods -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector

variable (s : Sector)

def EA := fourMean s.A 0 s.B s.X s.Y s.Z
def EZ := fourMean s.Z s.u s.A s.B s.X s.Y
def EY := fourMean s.Y (-s.y) s.A s.X s.B s.Z

theorem mean_A (hd : 0 < s.d) : Bounds s.onA s.EA := by
  have hn := s.hdx
  have hm := s.hxy
  have ht := s.y_le
  have hu := s.pos_u
  have hu' := s.hu
  have ha := s.ha
  have hb := ha.separate s.hb (by linarith) (by linarith) (by linarith)
  have hx := ha.separate s.hx (by linarith) (by linarith) (by linarith)
  have hy := ha.separate s.hy (by linarith) (by linarith) (by linarith)
  have hz := ha.separate s.hz (by linarith) (by linarith) (by linarith)
  exact four_mean ha hb hx hy hz (four_converges _ ha.1 hb hx hy hz)
    fun q h h' => ⟨q,h,h',rfl⟩

theorem mean_Z : Bounds s.onZ s.EZ := by
  have hn := s.hdx
  have hm := s.hxy
  have ht := s.y_le
  have hu := s.pos_u
  have hu' := s.hu
  have hd := s.hd
  have hz := s.hz
  have ha := hz.separate s.ha (by linarith) (by linarith) (by linarith)
  have hb := hz.separate s.hb (by linarith) (by linarith) (by linarith)
  have hx := hz.separate s.hx (by linarith) (by linarith) (by linarith)
  have hy := hz.separate s.hy (by linarith) (by linarith) (by linarith)
  exact four_mean hz ha hb hx hy (four_converges _ hz.1 ha hb hx hy)
    fun q h h' => ⟨q,h,h',rfl⟩

theorem mean_Y (hl : s.x < s.y) : Bounds s.onY s.EY := by
  have hn := s.hdx
  have ht := s.y_le
  have hu := s.pos_u
  have hu' := s.hu
  have hd := s.hd
  have hy := s.hy
  have ha := hy.separate s.ha (by linarith) (by linarith) (by linarith)
  have hx := hy.separate s.hx (by linarith) (by linarith) (by linarith)
  have hb := hy.separate s.hb (by linarith) (by linarith) (by linarith)
  have hz := hy.separate s.hz (by linarith) (by linarith) (by linarith)
  exact four_mean hy ha hx hb hz (four_converges _ hy.1 ha hx hb hz)
    fun q h h' => ⟨q,h,h',rfl⟩

theorem strict_actual {h : ℝ} (hd : 0 < s.d) (hh : 0 < h)
    (hz : s.EZ = s.EA+4-5*s.u) (hc : Bounds s.onChord (s.EA+h)) :
    s.x+s.y+s.d < 1 ∧ s.γ < 1/2 :=
  s.strict hd hh (s.mean_A hd) (hz ▸ s.mean_Z) hc

theorem exclude_XB {h β a : ℝ} (hx : s.x = s.d) (hd : 0 < s.d) (hy : s.x < s.y)
    (hh : 0 < h) (hb : 0 < β) (hz : s.EZ=s.EA+4-5*s.u) (hy' : s.EY=s.EA-4+5*s.y)
    (hc : Bounds s.onChord (s.EA+h)) (hn : ‖s.B‖ ≠ ‖s.X‖)
    (hj : ‖s.X‖ < ‖s.B‖ → s.XB a β) : False := by
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact s.no_B_nearer hx hd hh hl (s.mean_A hd) hc
  · exact s.no_X_before_B hx hd hy hh hb (hj hl) (hy' ▸ s.mean_Y hy) (hz ▸ s.mean_Z) hc

theorem exclude_YX {h a : ℝ} (hy : s.y = s.x) (hd : s.d < s.x) (hh : 0 < h)
    (hc : Bounds s.onChord (s.EA+h)) (hn : ‖s.X‖ ≠ ‖s.Y‖)
    (hf : ‖s.X‖ < ‖s.Y‖ → Bounds s.onYminus (s.EA-4))
    (hg : ‖s.Y‖ < ‖s.X‖ → s.YX a) : False := by
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact s.no_X_nearer hy hd hh (hf hl) hc
  · exact s.no_Y_nearer hy hd (hg hl)

end HeunSpectralTrees.LowContact.Sector
