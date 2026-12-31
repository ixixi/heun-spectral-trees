module
public import HeunSpectralTrees.LowContact.Forms
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Linarith

/-! # Integrability and phases on a normalized radial interval -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real Set MeasureTheory

def pieceMeasure : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

instance pieceMeasure_ne : NeZero pieceMeasure := by
  refine ⟨?_⟩
  rw [pieceMeasure,Ne,Measure.restrict_eq_zero,Real.volume_Ioo]
  simp

theorem on_piece : ∀ᵐ t ∂pieceMeasure, t ∈ Ioo (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

def beta (r s t : ℝ) : ℂ := (t:ℂ)^(r:ℂ) * (1-(t:ℂ))^(s:ℂ)

theorem beta_integrable {r s : ℝ} (hr : -1 < r) (hs : -1 < s)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) :
    Integrable (fun t => beta r s t * f t) pieceMeasure := by
  have h := Complex.betaIntegral_convergent (u := r+1) (v := s+1)
    (by simp;linarith) (by simp;linarith)
  rw [add_sub_cancel_right,add_sub_cancel_right] at h
  have hh := h.mul_continuousOn (show ContinuousOn f (uIcc 0 1) by
    simpa [uIcc_of_le zero_le_one] using hf)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hh
  exact hh

theorem beta_phase {r s t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Phase (beta r s t) 0 := by
  have h : 0 < t^r*(1-t)^s := mul_pos (Real.rpow_pos_of_pos ht.1 _)
    (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)
  have he := phase_real_mul (a := 0) h
  rw [turn_zero,mul_one,Complex.ofReal_mul,Complex.ofReal_cpow ht.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le),Complex.ofReal_sub,Complex.ofReal_one] at he
  exact he


theorem rotated_weight {z : ℂ} {a c k r s t w : ℝ} (h : Phase z (a/k))
    (ht : t ∈ Ioo (0:ℝ) 1) (hw : 0 < w) :
    Phase (beta r s t * (w * turn (c/k) * z)) ((a+c)/k) := by
  have he := phase_mul (beta_phase (r := r) (s := s) ht)
    (phase_mul (phase_real_mul (a := c/k) hw) h)
  rwa [zero_add,← add_div,add_comm c a] at he

def kernel (k : ℝ) (X : ℂ) (r : ℝ) : ℂ := (1-(r:ℂ)/X)^(-((k:ℂ)⁻¹))

theorem phase_kernel {k a r : ℝ} {X : ℂ} (hx : Phase X a) (ha : 0 < a)
    (ha' : a < 2) (hr : 0 < r) :
    Phase (kernel k X r) (δ X r/k) := by
  have hp : Phase r 0 := by simpa [turn_zero] using phase_real_mul (a := 0) hr
  apply factor_phase
  intro e
  have he := (hp.div hx).2
  rw [sub_eq_zero.mp e |>.symm, norm_one,Complex.ofReal_one,one_mul] at he
  have he' : turn (0-a) = 1 := he.symm
  rcases le_or_gt a 1 with h|h
  · have hu : turn (0-a) * turn a = 1 := by rw [← turn_add,sub_add_cancel,turn_zero]
    rw [he',one_mul] at hu
    have hw := turn_arg (x := a) (by linarith) h
    rw [hu, Complex.arg_one] at hw
    nlinarith [pi_pos]
  · have hv := (hp.div hx).plus_two.im_pos (by linarith) (by linarith)
    rw [← sub_eq_zero.mp e] at hv
    simp at hv

theorem kernel_continuous {k a R : ℝ} {X : ℂ} (hx : Phase X a)
    (ha : 0 < a) (ha' : a < 2) :
    ContinuousOn (kernel k X) (Icc 0 R) := by
  intro r hr
  apply ContinuousAt.continuousWithinAt
  have hs : 1-(r:ℂ)/X ∈ Complex.slitPlane := by
    rcases hr.1.eq_or_lt with h|h
    · subst r; simp
    have hp : Phase r 0 := by simpa [turn_zero] using phase_real_mul (a := 0) h
    rcases lt_trichotomy a 1 with h₁|h₁|h₁
    · have hn := (hp.div hx).im_neg (by linarith) (by linarith)
      exact .inr (by simpa using hn.ne)
    · have hn := (hp.div hx).plus_two.re_nonpos (by linarith) (by linarith)
      exact .inl (by simp;linarith)
    · have hn := (hp.div hx).plus_two.im_pos (by linarith) (by linarith)
      exact .inr (by simpa using hn.ne')
  exact (continuousAt_cpow_const hs).comp
    (f := fun x : ℝ => 1-(x:ℂ)/X) (by fun_prop)

end HeunSpectralTrees.LowContact
