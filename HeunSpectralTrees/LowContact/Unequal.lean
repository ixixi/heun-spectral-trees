module
public import HeunSpectralTrees.LowContact.Second
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Eliminating all further double contacts when the exchanged angle is positive -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact

theorem Phase.unequal {p q : ℂ} {u : ℝ} (hp : Phase p u) (hq : Phase q u) (hne : p ≠ q) :
    ‖p‖ ≠ ‖q‖ := fun h => hne (hp.2.trans ((congrArg (fun r : ℝ => (r:ℂ)*turn u) h).trans hq.2.symm))

namespace Sector
variable (s : Sector) {a b m n z : ℝ} {C : ℂ}

def alignmentYX (C : ℂ) (m n : ℝ) :=
  if ‖s.Y‖ < ‖s.X‖ then s.wx*s.smallY= -(C*n) ∧ s.wx*s.largeX= -Complex.I*C*m
  else s.rotatedY= -(C*n)

def alignmentXB (C : ℂ) (a b m : ℝ) :=
  ‖s.X‖ < ‖s.B‖ → s.wx*s.smallX= -Complex.I*C*m ∧ s.wx*s.largeB=C*(b+(1+Complex.I)*a)

theorem second_YX (hy : s.y=s.x) (hd : 0 < s.d) (hx : s.d < s.x)
    (hn : s.Y ≠ s.X) (hb₁ : s.B ≠ s.X) (hb₂ : s.B ≠ s.Y)
    (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn' : 0 < n)
    (hA : s.periodA=C*a) (hD : s.periodD=C*(b+Complex.I*a)) (hY : s.alignmentYX C m n) :
    False := by
  unfold alignmentYX at hY
  split at hY
  · rename_i h
    exact s.no_inward_YX hy hx h hc hn' hm hY.1 hY.2
  · rename_i h
    have hv := s.hy.unequal (show Phase s.X (-s.y) by rw [hy];exact s.hx) hn
    have h₁ := s.phase_A (by rw [hA];exact mul_ne_zero hc (by exact_mod_cast ha.ne'))
    have h₂ := s.EA_range hd
    obtain ⟨_,hh,hh',hp⟩ := prescribed_h hc ha hb hA hD h₁
    exact s.no_outward_YX hy hx (lt_of_le_of_ne (not_lt.mp h) hv.symm) ha hn' hA hY h₁
      (by linarith [s.pos_u]) (by linarith [s.hxy]) hh (s.D_relation hd hb₁ hb₂ hp hh hh')

theorem second_XB (hx : s.x=s.d) (hd : 0 < s.d) (hy : s.x < s.y)
    (hb₁ : s.B ≠ s.X) (hb₂ : s.B ≠ s.Y)
    (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) (hz : 0 < z)
    (hA : s.periodA=C*a) (hD : s.periodD=C*(b+Complex.I*a)) (hY : s.periodY= -(C*n))
    (hZ : s.periodZ= -(C*z)) (hB : s.alignmentXB C a b m) :
    False := by
  have hv := s.hb.unequal (show Phase s.X (-s.d) by rw [← hx];exact s.hx) hb₁
  have ht : s.periodA ≠ 0 := by rw [hA];exact mul_ne_zero hc (by exact_mod_cast ha.ne')
  obtain ⟨_,hh,hh',hp⟩ := prescribed_h hc ha hb hA hD (s.phase_A ht)
  have h₁ := s.D_relation hd hb₁ hb₂ hp hh hh'
  rcases lt_or_gt_of_ne hv with h|h
  · exact s.no_B_nearer hx hd hh h (s.mean_A hd) h₁
  obtain ⟨hX,hB'⟩ := hB h
  have hn' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h₂ := s.Y_relation hd hy ht (div_pos hn ha)
    (by rw [hY,hA,Complex.ofReal_div];field_simp)
  have h₃ := s.Z_relation hd ht (div_pos hz ha)
    (by rw [hZ,hA,Complex.ofReal_div];field_simp)
  obtain ⟨_,hl,hu,he⟩ := prescribed_XB (turn_ne _) hc ha hb hm hX hB'
  obtain ⟨_,⟨j⟩⟩ := s.jump_XB (hd.trans_le s.hdx) hy h hl hu he
  exact s.no_X_before_B hx hd hy hh hl j (h₂ ▸ s.mean_Y hy) (h₃ ▸ s.mean_Z) h₁

end Sector
end HeunSpectralTrees.LowContact
