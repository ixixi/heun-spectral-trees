module
public import HeunSpectralTrees.LowContact.Integrals
public import HeunSpectralTrees.LowContact.Reciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Principal phases immediately after exchanging two rays -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real

variable {A B C : ℂ} {a b : ℝ}

theorem after (ha : A = C*a) (hb : Complex.I*C*b = A+Complex.I*(B-A)) :
    B=C*(b+(1+Complex.I)*a) ∧ B-A=C*(b+Complex.I*a) := by
  have h : B-A=C*(b+Complex.I*a) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc
      Complex.I*(B-A) = Complex.I*C*b-A := by rw [hb];ring
      _ = Complex.I*(C*(b+Complex.I*a)) := by
        rw [ha]
        linear_combination -(C*a)*Complex.I_sq
  exact ⟨by rw [← sub_add_cancel B A,h,ha];ring,h⟩

def principal (z : ℂ) := 4*(z.arg/π)

theorem principal_phase {z : ℂ} (h : z ≠ 0) : Phase z (principal z/4) := by
  rw [principal,mul_div_cancel_left₀ _ (show (4:ℝ) ≠ 0 by norm_num)]
  exact phase_arg h

theorem principal_range {z : ℂ} (h : 0 < z.re) (h' : 0 < z.im) :
    0 < principal z ∧ principal z < 2 := by
  have hm := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl h)
  have hlo := arg_pos h'
  unfold principal
  constructor
  · exact mul_pos (by norm_num) (div_pos hlo pi_pos)
  · have ht : z.arg/π < 1/2 := (div_lt_iff₀ pi_pos).mpr (by linarith)
    linarith

theorem principal_small {z : ℂ} (h : z.im < z.re) (h' : 0 < z.im) :
    0 < principal z ∧ principal z < 1 := by
  obtain ⟨hl,hu⟩ := principal_range (h'.trans h) h'
  have hs : (z*turn (-(1/4))).im < 0 := by
    rw [Complex.mul_im,turn_im,turn_re,mul_neg,sin_neg,cos_neg,mul_one_div,
      sin_pi_div_four,cos_pi_div_four]
    have hn := mul_lt_mul_of_pos_right h (show 0 < √(2:ℝ)/2 by positivity)
    linarith
  have ht := (principal_phase (ne_im h')).sign (b := 1/4) (by linarith) (by linarith)
  exact ⟨hl,by linarith [mt ht.1.mpr hs.not_ge]⟩

theorem after_phases (hc : C ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (hA : A = C*a) (hB : Complex.I*C*b=A+Complex.I*(B-A)) :
    (0 < principal ((B-A)/A) ∧ principal ((B-A)/A) < 2) ∧
    (0 < principal (B/A) ∧ principal (B/A) < 1) := by
  obtain ⟨hm,hn⟩ := after hA hB
  have ht : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [hn,hm,hA,mul_div_mul_left _ _ hc,mul_div_mul_left _ _ hc]
  have he : ((b:ℂ)+Complex.I*a)/a = (↑(b/a):ℂ)+Complex.I := by
    rw [Complex.ofReal_div,add_div,mul_div_cancel_right₀ _ ht]
  have he' : ((b:ℂ)+(1+Complex.I)*a)/a = (↑(b/a):ℂ)+(1+Complex.I) := by
    rw [Complex.ofReal_div,add_div,mul_div_cancel_right₀ _ ht]
  rw [he,he']
  exact ⟨principal_range (by simpa using div_pos hb ha) (by simp),
    principal_small (by simp; linarith [div_pos hb ha]) (by simp)⟩

end HeunSpectralTrees.LowContact
