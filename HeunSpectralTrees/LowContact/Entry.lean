module
public import HeunSpectralTrees.LowContact.Contact
public import HeunSpectralTrees.LowContact.Normalize
import Mathlib.Tactic.Linarith

/-! # The chord at entry and at a return to the original order -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real MeasureTheory

theorem Phase.difference {q p : ℂ} (hq : Phase q 0) (hp : Phase p 0) (hl : ‖p‖ < ‖q‖) :
    Phase (q-p) 0 := by
  have he : q-p = (↑(‖q‖-‖p‖):ℂ) := by
    rw [Complex.ofReal_sub]
    exact congrArg₂ (·-·) (by simpa [turn_zero] using hq.2) (by simpa [turn_zero] using hp.2)
  rw [he]
  exact phase_pos_real (sub_pos.mpr hl)

namespace Sector
variable (s : Sector)

def entrance := prefixW 4 ‖s.A‖ ‖s.B‖ (three 4 s.X s.Y s.Z)
def past := tailW 4 ‖s.A‖ ‖s.B‖ 1 (three 4 s.X s.Y s.Z)
def present := tailW 4 ‖s.A‖ ‖s.B‖ (-1) (three 4 s.X s.Y s.Z)

theorem entry_B (hd : s.d=0) : Phase s.B 0 := by
  simpa [hd] using s.hb

theorem entry_angle (hd : s.d=0) : s.γ=0 := by
  have ht := (s.entry_B hd).difference s.ha (chord_farther s.ha s.hc s.hg s.hg')
  have hm := ht.arg_eq (by norm_num) (by norm_num)
  have hg := s.hc.arg_eq (by linarith [s.hg']) (by linarith [s.hg])
  have := mul_left_cancel₀ pi_pos.ne' (hm.symm.trans hg)
  linarith

theorem entry_chord (hd : s.d=0) {r : ℝ}
    (h : Cut 0 ‖s.A‖ ‖s.B‖ (fun p => entryValue s.X s.Y s.Z p+ -1) r) :
    s.onChord r := by
  obtain ⟨p,hp,hl,hu,rfl⟩ := h
  refine ⟨p,0,by simpa using hp,le_rfl,s.hd,hl,?_,?_⟩
  · rcases hu.eq_or_lt with e|e
    · exact Or.inr ((s.entry_B hd).2.trans ((congrArg
        (fun r : ℝ => (r:ℂ)*turn 0) e.symm).trans hp.2.symm))
    · exact Or.inl (by rw [s.entry_angle hd,neg_zero];exact (s.entry_B hd).difference hp e)
  · unfold chord entryValue pair
    rw [s.entry_angle hd,hd]
    ring

theorem entry_range {p : ℂ} (hp : Phase p 0) (hx : 0 < s.x) :
    -1 ≤ entryValue s.X s.Y s.Z p ∧ entryValue s.X s.Y s.Z p ≤ 2 := by
  have ht := s.hxy
  have hu := s.y_le
  have hz := ((hp.div s.hz).delta_neg (by linarith [s.hu]) (by linarith [s.pos_u]))
  have hX := (hp.div s.hx).delta_back (by linarith) (by linarith)
  have hY := (hp.div s.hy).delta_back (by linarith) (by linarith)
  unfold entryValue pair δ
  constructor <;> linarith [hX.1,hX.2,hY.1,hY.2,hz.1,hz.2,s.pos_u]

theorem at_entrance (hd : s.d=0) (hx : 0 < s.x) :
    (∃ e, Phase s.entrance (e/4) ∧ -1 ≤ e ∧ e ≤ 2) ∧
    (∃ t, Phase s.present (t/4) ∧ Bounds s.onChord t ∧ -2 ≤ t ∧ t ≤ 1) := by
  have h := onRay_three (B := ‖s.B‖) (k := 4) s.hx s.hy s.hz hx
    (by linarith [s.x_le]) s.pos_u s.hu s.hxy (by linarith [s.y_le])
  have ha := norm_pos_iff.mpr s.ha.1
  have hb := chord_farther s.ha s.hc s.hg s.hg'
  have hf := opening_integrable (by norm_num) ha hb h
  have hg := second_integrable (c := -1) (by norm_num) ha hb h
  constructor
  · obtain ⟨e,he,he'⟩ := integral_bounds (l := -1) (u := 2) (by norm_num)
      hf (opening_phase ha hb h) (by rintro _ ⟨p,hp,_,_,rfl⟩;exact s.entry_range hp hx) (by norm_num)
    have h₁ := he'.lower (c := -1) (by rintro _ ⟨p,hp,_,_,rfl⟩;exact (s.entry_range hp hx).1)
    have h₂ := he'.upper (c := 2) (by rintro _ ⟨p,hp,_,_,rfl⟩;exact (s.entry_range hp hx).2)
    exact ⟨e,he,h₁,h₂⟩
  · have hv : ∀ r, Cut 0 ‖s.A‖ ‖s.B‖ (fun p => entryValue s.X s.Y s.Z p+ -1) r →
        -2 ≤ r ∧ r ≤ 1 := by
      rintro _ ⟨p,hp,_,_,rfl⟩
      constructor <;> linarith [s.entry_range hp hx]
    obtain ⟨t,ht,ht'⟩ := integral_bounds (by norm_num) hg (second_phase ha hb h) hv (by norm_num)
    refine ⟨t,ht,⟨?_,?_⟩,ht'.lower fun _ i => (hv _ i).1,ht'.upper fun _ i => (hv _ i).2⟩
    · exact fun hc => ht'.lower fun _ i => hc _ (s.entry_chord hd i)
    · exact fun hc => ht'.upper fun _ i => hc _ (s.entry_chord hd i)

end Sector
end HeunSpectralTrees.LowContact
