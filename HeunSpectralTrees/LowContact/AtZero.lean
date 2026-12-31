module
public import HeunSpectralTrees.LowContact.Relations
import Mathlib.Tactic.Linarith

/-! # The four real lift identities on the contact face -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Sector

variable (s : Sector) {a b m n z : ℝ} {C X Y : ℂ}

theorem entrance_lower (hx : 0 < s.x) :
    -(1-s.u) ≤ liftError 4 0 s.entrance := by
  have h := onRay_three (B := ‖s.B‖) (k := 4) s.hx s.hy s.hz hx
    (by linarith [s.x_le]) s.pos_u s.hu s.hxy (by linarith [s.y_le])
  have ha := norm_pos_iff.mpr s.ha.1
  have hb := chord_farther s.ha s.hc s.hg s.hg'
  have he : ∀ r, Cut 0 0 ‖s.A‖ (entryValue s.X s.Y s.Z) r → -(1-s.u) ≤ r ∧ r ≤ 2 := by
    rintro _ ⟨p,hp,_,_,rfl⟩
    refine ⟨?_,(s.entry_range hp hx).2⟩
    have ht := s.hxy
    have hu := s.y_le
    have hz := ((hp.div s.hz).delta_neg (by linarith [s.hu]) (by linarith [s.pos_u])).1
    have hX := ((hp.div s.hx).delta_back (by linarith) (by linarith)).1
    have hY := ((hp.div s.hy).delta_back (by linarith) (by linarith)).1
    unfold entryValue pair δ
    linarith
  obtain ⟨e,hp,hp'⟩ := integral_bounds (by norm_num) (opening_integrable (by norm_num) ha hb h)
    (opening_phase ha hb h) he (by linarith [s.pos_u])
  have h₁ := hp'.lower fun _ i => (he _ i).1
  have h₂ := hp'.upper fun _ i => (he _ i).2
  have hv := liftError_eq (θ := 0) (e := e) (W := s.entrance) (by norm_num : (0:ℝ)<4)
    (by rw [mul_zero,zero_add];exact hp) (by linarith [s.pos_u]) (by linarith)
  rwa [hv.1]

theorem entry_relations (hd : s.d=0) (hx : 0 < s.x)
    (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) (hz : 0 < z)
    (hA : s.entrance=C*a) (hB : s.entrance+s.past=Complex.I*C*b) (hX : X= -Complex.I*C*m)
    (hY : Y= -(C*n)) (hZ : s.periodZ= -(C*z)) :
    let e := liftError 4 0 s.entrance
    let V := s.entrance+s.present
    liftError 4 (-s.x) X = e-2+5*s.x ∧ liftError 4 (-s.y) Y = e-4+5*s.y ∧
    s.EZ = e+4-5*s.u ∧ liftError 4 (-s.d) V = e+principal (V/s.entrance)+5*s.d := by
  obtain ⟨hB',hD⟩ := new_period hA hB
  obtain ⟨⟨e,he,h₁,h₂⟩,⟨t,ht,ht',h₃,h₄⟩⟩ := s.at_entrance hd hx
  have hv := liftError_eq (θ := 0) (e := e) (W := s.entrance) (by norm_num : (0:ℝ)<4)
    (by rw [mul_zero,zero_add];exact he) (by linarith) (by linarith)
  obtain ⟨h,hh,hh',hp⟩ := prescribed_h hc ha hb hA hD he
  have eq := single_turn ht hp (by linarith) (by linarith)
  have hs := s.short (e := e) (h := h) (by linarith [s.hsum]) (eq ▸ ht')
  have hmax : max 0 (s.u+s.d-1) ≤ s.d := max_le s.hd (by linarith [s.hu])
  have hlo := s.entrance_lower hx
  rw [hv.1] at hlo
  dsimp only
  rw [hv.1]
  exact s.relations hc ha hb hm hn hz hA hB' hX hY hZ he hlo (by linarith)

end HeunSpectralTrees.LowContact.Sector
