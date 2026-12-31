module
public import HeunSpectralTrees.LowContact.Rays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The contribution from the opposite side of the chord

Compare oriented vectors before and after rotation without differentiating
the argument at the negative real axis.
-/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real
open scoped ComplexConjugate

theorem minus_arg {z : ℂ} (h : z.re ≤ 0) :
    1-z ≠ 0 ∧ -(π/2) < (1-z).arg ∧ (1-z).arg < π/2 := by
  have hp : 0 < (1-z).re := by simp; linarith
  exact ⟨fun e => hp.ne' (by rw [e]; rfl), Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl hp),
    Complex.arg_lt_pi_div_two_iff.mpr (.inl hp)⟩

theorem clockwise {z w : ℂ} {ψ : ℝ}
    (hψ : 0 ≤ ψ) (hψ' : ψ ≤ 1/2) (hr : w * turn ψ = z)
    (hz : z.re ≤ 0) (hi : z.im ≤ 0) (hw : w.re ≤ 0) :
    delta w - delta z ≤ ψ := by
  obtain ⟨nz,hl,hu⟩ := minus_arg hz
  obtain ⟨nw,hl',hu'⟩ := minus_arg hw
  have hs : 0 ≤ (turn ψ).im := by
    rw [turn_im]
    exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hψ) (by nlinarith [pi_pos])
  have hc : (turn ψ).re ≤ 1 := by rw [turn_re]; exact cos_le_one _
  have ha : ((1-w)*turn ψ).arg = (1-w).arg + π*ψ := by
    have ht := turn_arg (x := ψ) (by linarith) (by linarith)
    rw [Complex.arg_mul nw (turn_ne _) (by rw [ht]; constructor <;> nlinarith [pi_pos]),ht]
  have hb : 0 ≤ (1-z).arg := Complex.arg_nonneg_iff.mpr (by simpa using hi)
  have hm : (1-z).arg ≤ ((1-w)*turn ψ).arg := by
    apply (arg_compare nz (mul_ne_zero nw (turn_ne _)) (by linarith [pi_pos])
      (by rw [ha]; nlinarith [pi_pos]) (by rw [ha]; nlinarith [pi_pos])).mpr
    rw [sub_mul,one_mul,hr]
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_im,Complex.sub_re,
      Complex.one_re,Complex.one_im]
    nlinarith only [mul_nonneg (show 0 ≤ 1-z.re by linarith) hs,
      mul_nonneg_of_nonpos_of_nonpos hi (sub_nonpos.mpr hc)]
  rw [ha] at hm
  unfold delta
  field_simp
  linarith

theorem chord_Z {r s u ψ : ℝ} (hu : 1/2 ≤ u) (hu' : u < 1)
    (hψ : 0 ≤ ψ) (hψ' : ψ ≤ 1/3) (hs : 0 ≤ s) (hr : s ≤ r) :
    delta (r*turn (-(u+ψ))) - delta (s*turn (-u)) ≤ ψ := by
  have hi : (turn (-u)).im < 0 := (phase_turn _).im_neg (by linarith) (by linarith)
  have hd := delta_dec hi hs hr
  have h₁ : (turn (-u)).re ≤ 0 := by
    rw [turn_neg,Complex.conj_re]
    exact (phase_turn _).re_nonpos hu (by linarith)
  have h₂ : (turn (-(u+ψ))).re ≤ 0 := by
    rw [turn_neg,Complex.conj_re]
    exact (phase_turn _).re_nonpos (by linarith) (by linarith)
  refine le_trans (sub_le_sub_left hd _) ?_
  apply clockwise hψ (by linarith)
  · rw [mul_assoc,← turn_add,show -(u+ψ)+ψ = -u by ring]
  · simpa using mul_nonpos_of_nonneg_of_nonpos (hs.trans hr) h₁
  · simpa using mul_nonpos_of_nonneg_of_nonpos (hs.trans hr) hi.le
  · simpa using mul_nonpos_of_nonneg_of_nonpos (hs.trans hr) h₂

end HeunSpectralTrees.LowContact
