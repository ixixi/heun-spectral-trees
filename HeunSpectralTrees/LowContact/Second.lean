module
public import HeunSpectralTrees.LowContact.Negative
public import HeunSpectralTrees.LowContact.Forced
public import HeunSpectralTrees.LowContact.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The second contact of a pair, with periods given by their lengths -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real

variable {U V C W : ℂ} {a b r e : ℝ}

theorem prescribed_negative (ha : 0 < a) (hb : 0 < b)
    (hA : U=C*a) (hB : V= -(C*b)) (hp : Phase U (e/4)) : Phase V ((e-4)/4) := by
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have ht := (negative_rotation (w := V) hp (div_pos hb ha)
    (by rw [hA,hB,Complex.ofReal_div];field_simp)).minus_two
  rwa [show e/4+1-2=(e-4)/4 by ring] at ht

theorem prescribed_h (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (hA : U=C*a) (hB : V=C*(b+Complex.I*a)) (hp : Phase U (e/4)) :
    ∃ h : ℝ, 0 < h ∧ h < 2 ∧ Phase V ((e+h)/4) := by
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hv : V/U = (↑(b/a):ℂ)+Complex.I := by
    rw [hB,hA,mul_div_mul_left _ _ hc,add_div,mul_div_cancel_right₀ _ hn,Complex.ofReal_div]
  have hr : 0 < (V/U).re := by rw [hv];simpa using div_pos hb ha
  have hi : 0 < (V/U).im := by rw [hv];simp
  obtain ⟨h₁,h₂⟩ := principal_range hr hi
  have ht := phase_mul hp (principal_phase (ne_im hi))
  rw [mul_div_cancel₀ _ hp.1,← add_div] at ht
  exact ⟨_,h₁,h₂,ht⟩

theorem prescribed_YX (hw : W ≠ 0) (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (hU : W*U= -(C*a)) (hV : W*V= -Complex.I*C*b) : Phase (V/U) (2/4) := by
  have he : V/U = (↑(b/a):ℂ) * turn (2/4) := by
    rw [← mul_div_mul_left V U hw,hU,hV,turn_quarter,Complex.ofReal_div]
    have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
  rw [he]
  exact phase_real_mul (div_pos hb ha)

theorem prescribed_XB (hw : W ≠ 0) (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hU : W*U= -Complex.I*C*r) (hV : W*V=C*(b+(1+Complex.I)*a)) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ Phase (V/U) ((2+β)/4) := by
  let z : ℂ := (b+(1+Complex.I)*a)
  have hi : 0 < z.im := by simpa [z] using ha
  obtain ⟨hl,hu⟩ := principal_small (z := z) (by simp [z];linarith) hi
  have hp := phase_mul (phase_turn (2/4)) ((principal_phase (ne_im hi)).scale (inv_pos.mpr hr))
  rw [← add_div,turn_quarter] at hp
  have he : V/U = Complex.I * ((↑(r⁻¹):ℂ)*z) := by
    have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [← mul_div_mul_left V U hw,hU,hV,Complex.ofReal_inv]
    change C*z/(-Complex.I*C*r) = _
    rw [div_eq_iff (by exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hc) hn)]
    field_simp
    ring_nf
    simp [Complex.I_sq]
  exact ⟨_,hl,hu,he.symm ▸ hp⟩

namespace Sector
variable (s : Sector)

def wx := turn (-5*s.x/4)

theorem no_inward_YX (hy : s.y=s.x) (hd : s.d < s.x) (hn : ‖s.Y‖ < ‖s.X‖)
    (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (hY : s.wx*s.smallY= -(C*a)) (hX : s.wx*s.largeX= -Complex.I*C*b) : False := by
  obtain ⟨_,⟨hj⟩⟩ := s.jump_YX hd hn (prescribed_YX (turn_ne _) hc ha hb hY hX)
  exact s.no_Y_nearer hy hd hj

theorem no_outward_YX {h : ℝ} (hy : s.y=s.x) (hd : s.d < s.x) (hn : ‖s.X‖ < ‖s.Y‖)
    (ha : 0 < a) (hb : 0 < b) (hA : U=C*a) (hY : s.rotatedY= -(C*b))
    (hp : Phase U (e/4)) (he₁ : -1 ≤ e) (he₂ : e ≤ 3)
    (hh : 0 < h) (hm : Bounds s.onChord (e+h)) : False := by
  obtain ⟨r,hr,hr'⟩ := s.before_Y hy hd hn
  have ht := s.minus_range hy hd hr'
  have eq := single_turn hr (prescribed_negative ha hb hA hY hp) (by linarith) (by linarith)
  exact s.no_X_nearer hy hd hh (eq ▸ hr') hm

end Sector
end HeunSpectralTrees.LowContact
