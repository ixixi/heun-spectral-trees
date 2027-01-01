module

public import HeunSpectralTrees.Spatial.Series
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! # Summing the real point-pairing kernel on a full turn -/

namespace HeunSpectralTrees.Spatial

open Real Set

noncomputable section

def phasor (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

def kernel (x : ℝ) := 1 - Real.cos x + (π-x)*Real.sin x

def modePair (n : ℕ) (x : ℝ) := coeff n *
  (Real.cos (((n:ℝ)+1)*x)+Real.cos (((n:ℝ)+2)*x))

theorem phasor_re (x : ℝ) : (phasor x).re = Real.cos x := Complex.exp_ofReal_mul_I_re x

theorem phasor_im (x : ℝ) : (phasor x).im = Real.sin x := Complex.exp_ofReal_mul_I_im x

theorem phasor_norm (x : ℝ) : ‖phasor x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem phasor_pow (n : ℕ) (x : ℝ) : phasor x ^ n = phasor (n*x) := by
  unfold phasor
  rw [← Complex.exp_nat_mul, Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

theorem gen_pairs (x : ℝ) :
    HasSum (fun n => modePair n x) (((1+phasor x)*gen (phasor x)).re) := by
  have h := Complex.hasSum_re ((gen_sum (phasor_norm x).le).mul_left (1+phasor x))
  refine h.congr_fun fun n => ?_
  rw [show (1+phasor x)*(coeff n*phasor x^(n+1)) =
    coeff n * (phasor x^(n+1)+phasor x^(n+2)) by ring]
  rw [phasor_pow,phasor_pow,Complex.re_ofReal_mul,Complex.add_re,phasor_re,phasor_re]
  simp [modePair]

theorem phasor_half (x : ℝ) :
    1 - phasor x = ((2*Real.sin (x/2):ℝ):ℂ) *
      (Complex.cos ((x/2-π/2:ℝ):ℂ) + Complex.sin ((x/2-π/2:ℝ):ℂ)*Complex.I) := by
  rw [← Complex.exp_mul_I]
  change 1 - phasor x = _ * phasor (x/2-π/2)
  apply Complex.ext
  · rw [Complex.sub_re,Complex.one_re,Complex.re_ofReal_mul,phasor_re,phasor_re,
      Real.cos_sub_pi_div_two]
    conv => lhs; rhs; arg 1; rw [← mul_div_cancel_left₀ x two_ne_zero, mul_div_assoc]
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (x/2)]
  · rw [Complex.sub_im,Complex.one_im,Complex.im_ofReal_mul,phasor_im,phasor_im,
      Real.sin_sub_pi_div_two]
    conv => lhs; rhs; arg 1; rw [← mul_div_cancel_left₀ x two_ne_zero, mul_div_assoc]
    rw [Real.sin_two_mul]
    ring

theorem phasor_arg {x : ℝ} (hx : x ∈ Ioo 0 (2*π)) :
    1-phasor x ∈ Complex.slitPlane ∧ Complex.arg (1-phasor x) = x/2-π/2 := by
  have hp : 0 < Real.sin (x/2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [hx.1]) (by linarith [hx.2])
  have hs : x/2-π/2 ∈ Ioc (-π) π := by
    constructor <;> linarith [hx.1,hx.2,Real.pi_pos]
  rw [phasor_half]
  constructor
  · apply Or.inl
    rw [← Complex.exp_mul_I,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,
      Real.cos_sub_pi_div_two]
    positivity
  · exact Complex.arg_mul_cos_add_sin_mul_I (by positivity) hs

theorem phasor_cancel (x : ℝ) : phasor x * phasor (-x) = 1 := by
  unfold phasor
  rw [← Complex.exp_add,Complex.ofReal_neg,neg_mul,add_neg_cancel,Complex.exp_zero]

theorem gen_value {x : ℝ} (hx : x ∈ Ioo 0 (2*π)) :
    ((1+phasor x)*gen (phasor x)).re = 2-kernel x := by
  obtain ⟨hp,ha⟩ := phasor_arg hx
  have hz := gen_closed (phasor_norm x) hp
  have hu := phasor_cancel x
  have he : (1+phasor x)*gen (phasor x) =
      1+phasor x+(phasor (-x)-phasor x)*Complex.log (1-phasor x) := by
    linear_combination (1+phasor (-x))*hz - (gen (phasor x)-1+Complex.log (1-phasor x))*hu
  rw [he,Complex.add_re,Complex.add_re,Complex.one_re,Complex.mul_re,Complex.sub_re,
    Complex.sub_im,Complex.log_im,ha,phasor_re,phasor_re,phasor_im,phasor_im,
    Real.sin_neg,Real.cos_neg]
  unfold kernel
  ring

theorem kernel_sum {x : ℝ} (hx : x ∈ Icc 0 (2*π)) :
    HasSum (fun n => modePair n x) (2-kernel x) := by
  rcases lt_or_eq_of_le hx.1 with h|h
  · rcases lt_or_eq_of_le hx.2 with h'|h'
    · rw [← gen_value (show x ∈ Ioo 0 (2*π) from ⟨h,h'⟩)]
      exact gen_pairs x
    · subst x
      have hh := gen_pairs (2*π)
      have he : phasor (2*π) = 1 := by simp [phasor,Complex.exp_two_pi_mul_I]
      rw [he] at hh
      have h₀ := gen_pairs 0
      rw [show phasor 0 = 1 by simp [phasor]] at h₀
      have h₁ : HasSum (fun n => modePair n 0) (2-kernel 0) := by
        simpa [modePair,kernel,one_add_one_eq_two,mul_two] using coeff_sum.add coeff_sum
      rw [h₀.unique h₁] at hh
      simpa [kernel] using hh
  · subst x
    simpa [modePair,kernel,one_add_one_eq_two,mul_two] using coeff_sum.add coeff_sum

end
end HeunSpectralTrees.Spatial
