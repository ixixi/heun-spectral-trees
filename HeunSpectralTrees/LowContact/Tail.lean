module
public import HeunSpectralTrees.LowContact.Jump
public import HeunSpectralTrees.LowContact.Near
import Mathlib.Tactic.Linarith

/-! # The witness on the tail of a ray -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact

/-- Values over a nonzero segment of a ray. The upper endpoint may be a root. -/
def Cut (θ l u : ℝ) (f : ℂ → ℝ) (r : ℝ) :=
  ∃ p, Phase p θ ∧ l ≤ ‖p‖ ∧ ‖p‖ ≤ u ∧ r = f p

namespace Sector
variable (s : Sector)

def commonYX (p : ℂ) := δ s.A p+δ s.B p+δ s.Z p
def commonXB (p : ℂ) := δ s.A p+δ s.Y p+δ s.Z p

def YX (a : ℝ) := Jump 4 a (a+2)
  (Cut (-s.x) 0 ‖s.Y‖ s.commonYX)
  (Cut (-s.x) ‖s.Y‖ ‖s.X‖ (fun p => s.commonYX p+1))

def XB (a β : ℝ) := Jump 4 a (a+2+β)
  (Cut (-s.x) 0 ‖s.X‖ s.commonXB)
  (Cut (-s.x) ‖s.X‖ ‖s.B‖ (fun p => s.commonXB p+1))

theorem no_Y_nearer {a : ℝ} (he : s.y=s.x) (hd : s.d < s.x) (h : s.YX a) : False := by
  obtain ⟨_,⟨p,hp,h₁,_,rfl⟩,_,⟨q,hq,_,h₂,rfl⟩,hm⟩ :=
    Jump.witness h (by norm_num) (by linarith)
  have hu := s.hu
  have hg := s.gap
  have hx := s.x_le
  have hd' := s.hd
  have hA := hq.falling hp (h₂.trans h₁) s.ha (by linarith) (by linarith)
  have hB := hq.falling hp (h₂.trans h₁) s.hb (by linarith) (by linarith)
  have hZ := ((hq.div s.hz).plus_two.delta_pos (by linarith) (by linarith)).1
  have hZ' := ((hp.div s.hz).plus_two.delta_pos (by linarith) (by linarith)).2
  unfold commonYX δ at *
  linarith

theorem tailpoint {a β : ℝ} (h : s.XB a β) (hb : 0 < β)
    (hd : 0 < s.x) (hy : s.x < s.y) :
    1 < s.u+s.x ∧ ∃ p, Phase p (-s.x) ∧ ‖p‖ ≤ ‖s.B‖ ∧ 1 < δ s.Y p + δ s.Z p := by
  obtain ⟨_,⟨p,hp,h₁,hp',rfl⟩,_,⟨q,hq,_,h₂,rfl⟩,hm⟩ :=
    Jump.witness h (by norm_num) (by linarith)
  have hu := s.hu
  have hg := s.gap
  have hx := s.x_le
  have hy' := s.y_le
  have hA := hq.falling hp (h₂.trans h₁) s.ha (by linarith) (by linarith)
  have hY := ((hq.div s.hy).delta_pos (by linarith) (by linarith)).1
  have hY' := ((hp.div s.hy).delta_pos (by linarith) (by linarith)).2
  have hd' : 1 < s.u+s.x := by
    by_contra! he
    have hZ := hq.falling hp (h₂.trans h₁) s.hz (by linarith) (by linarith)
    unfold commonXB δ at *
    linarith
  have hZ := ((hq.div s.hz).plus_two.delta_pos (by linarith) (by linarith)).1
  refine ⟨hd',p,hp,hp',?_⟩
  unfold commonXB δ at *
  linarith

end Sector

end HeunSpectralTrees.LowContact
