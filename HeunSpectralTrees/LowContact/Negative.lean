module
public import HeunSpectralTrees.LowContact.Tilt
public import HeunSpectralTrees.LowContact.Near
import Mathlib.Tactic.Linarith

/-! # A negative step at the nearer target -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact

theorem Jump.envelope {a e : ℝ} {s t : ℝ → Prop} (h : Jump 4 a e s t) :
    Bounds (fun x => s x ∨ t x) e := by
  have ha := h.first.lower fun _ he => (h.hs _ he).1
  have ha' := h.first.upper fun _ he => (h.hs _ he).2
  have hb := h.last.lower fun _ he => (h.ht _ he).1
  have hb' := h.last.upper fun _ he => (h.ht _ he).2
  have ht := h.total.rotate_im (e/4)
  rw [add_mul,Complex.add_im,sub_self,mul_zero,Real.sin_zero,mul_zero] at ht
  have hu := h.initial.sign (b := e/4) (by linarith [h.width,h.he.2])
    (by linarith [h.width,h.he.1])
  have hv := h.tail.sign (b := e/4) (by linarith [h.width,h.he.2])
    (by linarith [h.width,h.he.1])
  constructor
  · intro c hc
    have hp := h.first.lower fun _ hs => hc _ (Or.inl hs)
    have hq := h.last.lower fun _ hs => hc _ (Or.inr hs)
    by_contra! hh
    linarith [hu.2.mpr (by linarith),hv.2.mpr (by linarith)]
  · intro c hc
    have hp := h.first.upper fun _ hs => hc _ (Or.inl hs)
    have hq := h.last.upper fun _ hs => hc _ (Or.inr hs)
    by_contra! hh
    linarith [mt hu.1.mp (by linarith),mt hv.1.mp (by linarith)]

namespace Sector
variable (s : Sector)

def rotatedY := turn (-5*s.y/4) * s.lastY

theorem before_Y (hy : s.y=s.x) (hd : s.d < s.x) (hn : ‖s.X‖ < ‖s.Y‖) :
    ∃ r, Phase s.rotatedY (r/4) ∧ Bounds s.onYminus r := by
  obtain ⟨a,e,j,hz,hw⟩ := oblique_jump (θ := -s.x) (f := s.commonYX)
    (norm_pos_iff.mpr s.hx.1) hn (s.factors_YX hd)
    (trio_width (s.apart_A (s.hd.trans_lt hd)) s.hb.1 s.hz.1) (.inr rfl)
  have he : ∀ t, (Cut (-s.x) 0 ‖s.X‖ s.commonYX t ∨
      Cut (-s.x) ‖s.X‖ ‖s.Y‖ (fun q => s.commonYX q+ -1) t) → s.onYminus (-5*s.y+t) := by
    rintro _ (⟨p,hp,_,h₁,rfl⟩|⟨p,hp,_,h₁,rfl⟩)
    · exact ⟨p,0,by rwa [hy],h₁.trans hn.le,le_rfl,zero_le_one,by unfold commonYX;ring⟩
    · exact ⟨p,1,by rwa [hy],h₁,zero_le_one,le_rfl,by unfold commonYX;ring⟩
  have hp := phase_mul (phase_turn (-5*s.y/4)) j.total
  rw [hz,hw,← add_div] at hp
  refine ⟨_,hp,?_,?_⟩
  · intro c hc
    linarith [j.envelope.lower (c := c+5*s.y) (fun t hi => by linarith [hc _ (he _ hi)])]
  · intro c hc
    linarith [j.envelope.upper (c := c+5*s.y) (fun t hi => by linarith [hc _ (he _ hi)])]

theorem minus_range {r : ℝ} (hy : s.y=s.x) (hd : s.d < s.x)
    (h : Bounds s.onYminus r) : -6 ≤ r ∧ r ≤ 1 := by
  have hx := s.x_le
  have hu := s.hu
  have hg := s.gap
  have hp := s.hd
  constructor
  · apply h.lower
    rintro _ ⟨q,σ,hq,_,_,hσ,rfl⟩
    have hA := ((hq.div s.ha).delta_neg (by linarith) (by linarith)).1
    have hB := ((hq.div s.hb).delta_neg (by linarith) (by linarith)).1
    have hZ := ((hq.div s.hz).plus_two.delta_pos (by linarith) (by linarith)).1
    unfold δ
    linarith
  · apply h.upper
    rintro _ ⟨q,σ,hq,_,hσ,_,rfl⟩
    have hA := ((hq.div s.ha).delta_neg (by linarith) (by linarith)).2
    have hB := ((hq.div s.hb).delta_neg (by linarith) (by linarith)).2
    have hZ := ((hq.div s.hz).plus_two.delta_pos (by linarith) (by linarith)).2
    unfold δ
    linarith

end Sector
end HeunSpectralTrees.LowContact
