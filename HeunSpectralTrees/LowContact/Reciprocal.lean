module
public import HeunSpectralTrees.LowContact.Argument
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The reciprocal bound between two rays -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real

theorem inv_im_neg {z : ℂ} (hz : 0 < z.im) : z⁻¹.im < 0 := by
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hz) (Complex.normSq_pos.mpr (ne_im hz))

theorem arg_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg :=
  lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) fun e =>
    hz.ne' (Complex.arg_eq_zero_iff.mp e.symm).2

theorem endpoint {z : ℂ} (hz : 0 < z.im) :
    delta z - delta z⁻¹ = 1-z.arg/π := by
  have him := inv_im_neg hz
  have h₁ : 0 < (1-z⁻¹).im := by simpa using him
  have h₂ := arg_pos h₁
  have h₃ := Complex.arg_lt_pi_iff.mpr (Or.inr h₁.ne')
  have h₄ := arg_pos hz
  have h₅ := Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')
  have he : 1-z = -z*(1-z⁻¹) := by
    rw [neg_mul,mul_sub,mul_one,mul_inv_cancel₀ (ne_im hz),neg_sub]
  have hn := Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz
  unfold delta
  rw [he, Complex.arg_mul (neg_ne_zero.mpr (ne_im hz)) (ne_im h₁)
    (by constructor <;> linarith),hn]
  field_simp
  ring

theorem delta_bound {z : ℂ} (hz : 0 < z.im) :
    delta z < 1-z.arg/π := by
  linarith only [endpoint hz,delta_end_neg (inv_im_neg hz)]

theorem reciprocal_ratio {z : ℂ} (hz : 0 < z.im) {s t : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |delta (t*z)| + |delta (s*z⁻¹)| ≤ 1-z.arg/π := by
  have hp : 0 ≤ delta (t*z) := by simpa [delta_zero] using delta_inc hz le_rfl ht
  have hn : delta (s*z⁻¹) ≤ 0 := by
    simpa [delta_zero] using delta_dec (inv_im_neg hz) le_rfl hs
  have hu : delta (t*z) ≤ delta z := by simpa using delta_inc hz ht ht'
  have hl : delta z⁻¹ ≤ delta (s*z⁻¹) := by simpa using delta_dec (inv_im_neg hz) hs hs'
  rw [abs_of_nonneg hp,abs_of_nonpos hn,← sub_eq_add_neg,← endpoint hz]
  exact sub_le_sub hu hl

theorem reciprocal {P Q : ℂ} {b s t : ℝ}
    (hb : 0 < b) (hb' : b < 1) (h : (Q/P).arg = π*b)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |δ P (t*Q)| + |δ Q (s*P)| ≤ 1-b := by
  have hz : 0 < (Q/P).im := by
    have ha : 0 < (Q/P).arg := h.symm ▸ mul_pos pi_pos hb
    have hm : (Q/P).arg < π := by rw [h]; nlinarith [pi_pos]
    have hi := Complex.arg_nonneg_iff.mp ha.le
    refine lt_of_le_of_ne hi ?_
    intro e
    rcases Complex.arg_lt_pi_iff.mp hm with hr|hr
    · exact ha.ne' (Complex.arg_eq_zero_iff.mpr ⟨hr,e.symm⟩)
    · exact hr e.symm
  have hv := reciprocal_ratio hz hs hs' ht ht'
  rw [h,mul_div_cancel_left₀ _ pi_pos.ne',inv_div] at hv
  simpa only [δ,mul_div_assoc] using hv

end HeunSpectralTrees.LowContact
