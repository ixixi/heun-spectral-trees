module
public import HeunSpectralTrees.LowContact.Argument
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Lifting phases in a fixed semicircle, in units of π -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real

def Phase (z : ℂ) (a : ℝ) : Prop := z ≠ 0 ∧ z = (‖z‖:ℂ) * turn a

theorem phase_arg {z : ℂ} (hz : z ≠ 0) : Phase z (z.arg / π) := by
  refine ⟨hz,?_⟩
  rw [turn,mul_div_cancel₀ _ pi_pos.ne',Complex.norm_mul_exp_arg_mul_I]

theorem turn_re (x : ℝ) : (turn x).re = cos (π*x) := Complex.exp_ofReal_mul_I_re _

theorem norm_turn (x : ℝ) : ‖turn x‖ = 1 := by
  simp only [turn,Complex.norm_exp_ofReal_mul_I]

theorem phase_mul {z w : ℂ} {a b : ℝ} (h : Phase z a) (h' : Phase w b) :
    Phase (z*w) (a+b) := by
  refine ⟨mul_ne_zero h.1 h'.1,?_⟩
  calc
    z*w = ((‖z‖:ℂ)*turn a)*((‖w‖:ℂ)*turn b) := congrArg₂ (·*·) h.2 h'.2
    _ = _ := by rw [turn_add,norm_mul,Complex.ofReal_mul]; ring

theorem phase_real_mul {r a : ℝ} (hr : 0 < r) : Phase (r*turn a) a := by
  refine ⟨mul_ne_zero (by exact_mod_cast hr.ne') (turn_ne _),?_⟩
  rw [norm_mul,norm_turn,mul_one,Complex.norm_real,Real.norm_of_nonneg hr.le]

theorem phase_turn (a : ℝ) : Phase (turn a) a :=
  ⟨turn_ne _,by rw [norm_turn,Complex.ofReal_one,one_mul]⟩

theorem Phase.rotate_im {z : ℂ} {a : ℝ} (h : Phase z a) (b : ℝ) :
    (z * turn (-b)).im = ‖z‖ * sin (π*(a-b)) := by
  calc
    _ = (((‖z‖:ℂ)*turn a)*turn (-b)).im := congrArg Complex.im (congrArg (·*turn (-b)) h.2)
    _ = _ := by rw [mul_assoc,← turn_add,← sub_eq_add_neg,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,turn_im,zero_mul,add_zero]

theorem Phase.rotate_re {z : ℂ} {a : ℝ} (h : Phase z a) (b : ℝ) :
    (z * turn (-b)).re = ‖z‖ * cos (π*(a-b)) := by
  calc
    _ = (((‖z‖:ℂ)*turn a)*turn (-b)).re := congrArg Complex.re (congrArg (·*turn (-b)) h.2)
    _ = _ := by rw [mul_assoc,← turn_add,← sub_eq_add_neg,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,turn_re,zero_mul,sub_zero]

theorem Phase.sign {z : ℂ} {a b : ℝ} (h : Phase z a) (hl : -1 < a-b) (hu : a-b < 1) :
    (0 ≤ (z * turn (-b)).im ↔ b ≤ a) ∧ (0 < (z * turn (-b)).im ↔ b < a) := by
  rw [h.rotate_im, mul_nonneg_iff_of_pos_left (norm_pos_iff.mpr h.1),
    mul_pos_iff_of_pos_left (norm_pos_iff.mpr h.1)]
  have hlo : -π < π*(a-b) := by nlinarith [pi_pos]
  have hup : π*(a-b) < π := by nlinarith [pi_pos]
  rcases lt_trichotomy a b with hab|hab|hab
  · have hs := Real.sin_neg_of_neg_of_neg_pi_lt
      (mul_neg_of_pos_of_neg pi_pos (sub_neg.mpr hab)) hlo
    exact ⟨iff_of_false hs.not_ge hab.not_ge,iff_of_false hs.le.not_gt hab.le.not_gt⟩
  · simp [hab]
  · have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (sub_pos.mpr hab)) hup
    exact ⟨iff_of_true hs.le hab.le,iff_of_true hs hab⟩

theorem Phase.real_bound {z : ℂ} {a l u : ℝ} (h : Phase z a) (h₁ : l ≤ a)
    (h₂ : a ≤ u) (hw : u-l < 1) : 0 < (z*turn (-((l+u)/2))).re := by
  rw [h.rotate_re]
  refine mul_pos (norm_pos_iff.mpr h.1) (Real.cos_pos_of_mem_Ioo ?_)
  constructor <;> nlinarith [pi_pos, mul_pos pi_pos (show 0 < 1-(u-l) by linarith),
    mul_nonneg pi_pos.le (sub_nonneg.mpr h₁), mul_nonneg pi_pos.le (sub_nonneg.mpr h₂)]

theorem phase_lift {z : ℂ} {l u : ℝ} (h₁ : l ≤ u) (hw : u-l < 1)
    (hz : 0 < (z*turn (-((l+u)/2))).re)
    (hl : 0 ≤ (z*turn (-l)).im) (hu : (z*turn (-u)).im ≤ 0) :
    ∃ a, Phase z a ∧ l ≤ a ∧ a ≤ u := by
  set b := (l+u)/2
  set w := z*turn (-b)
  have hne : w ≠ 0 := fun e => hz.ne (by rw [e]; rfl)
  have he : Phase z (w.arg / π + b) := by
    have ht := phase_mul (phase_arg hne) (phase_turn b)
    rw [show w*turn b = z by
      rw [show w = z * turn (-b) from rfl,mul_assoc,← turn_add,neg_add_cancel,
        turn_zero,mul_one]] at ht
    exact ht
  have htop : w.arg / π < 1/2 :=
    (div_lt_iff₀ pi_pos).mpr (by linarith [Complex.arg_lt_pi_div_two_iff.mpr (.inl hz)])
  have hbot : -(1/2) < w.arg / π :=
    (lt_div_iff₀ pi_pos).mpr (by linarith [Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl hz)])
  have hx := he.sign (b := l) (by unfold b; linarith) (by unfold b; linarith)
  have hy := he.sign (b := u) (by unfold b; linarith) (by unfold b; linarith)
  exact ⟨_,he,hx.1.mp hl,le_of_not_gt fun e => hu.not_gt (hy.2.mpr e)⟩

end HeunSpectralTrees.LowContact
