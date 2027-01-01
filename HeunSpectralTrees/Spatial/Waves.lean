module

public import HeunSpectralTrees.Phase.Means
public import HeunSpectralTrees.Spatial.Kernel

@[expose] public section

/-! # Squared wave averages and concatenation of adjacent arcs -/

namespace HeunSpectralTrees.Spatial

open HeunSpectralTrees.Phase Real

noncomputable section

theorem wave_sq (x : ℝ) : x^2*‖wave x‖^2 = 2*(1-Real.cos x) := by
  have h := congrArg (fun z : ℂ => ‖z‖^2) (wave_mul x)
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,mul_comm Complex.I,Complex.sq_norm (Complex.exp _ - 1),
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.one_re,Complex.one_im] at h
  linarith only [h,Real.sin_sq_add_cos_sq x]

theorem wave_neg_sq (x : ℝ) : ‖wave (-x)‖^2 = ‖wave x‖^2 := by
  by_cases hx : x = 0
  · simp [hx]
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [wave_sq, ← Real.cos_neg, ← wave_sq,neg_sq]

theorem wave_join {n : ℝ} (hn : n ≠ 0) (x y : ℝ) :
    (x:ℂ)*wave (n*x) + (y:ℂ)*wave (-(n*y)) =
      ((x+y:ℝ):ℂ)*wave (n*(x+y))*phasor (-(n*y)) := by
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hn))
  have h (u : ℝ) : Complex.I*n*((u:ℂ)*wave (n*u)) = phasor (n*u)-1 := by
    rw [← mul_assoc,mul_assoc Complex.I,← Complex.ofReal_mul,wave_mul,
      mul_comm Complex.I,phasor]
  have h' : Complex.I*n*((y:ℂ)*wave (-(n*y))) = 1-phasor (-(n*y)) := by
    simpa [Complex.ofReal_neg,mul_neg,neg_mul] using congrArg Neg.neg (h (-y))
  have hc : phasor (n*(x+y))*phasor (-(n*y)) = phasor (n*x) := by
    unfold phasor
    rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add]
    ring_nf
  rw [mul_add,h,h',← mul_assoc,h,sub_mul,hc,one_mul]
  ring

theorem wave_join_sq {n : ℝ} (hn : n ≠ 0) (x y : ℝ) :
    x*y*‖wave (n*x)-wave (-(n*y))‖^2 =
      (x+y)*(x*‖wave (n*x)‖^2+y*‖wave (n*y)‖^2)-(x+y)^2*‖wave (n*(x+y))‖^2 := by
  have he := congrArg (fun z : ℂ => ‖z‖^2) (wave_join hn x y)
  rw [norm_mul,phasor_norm,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
    sq_abs] at he
  rw [← he, ← wave_neg_sq (n*y)]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  ring

theorem wave_integral (x : ℝ) :
    ‖wave x‖^2 = ∫ t in (0:ℝ)..1, 2*(1-t)*Real.cos (x*t) := by
  let f := fun t : ℝ => 2*(x*(1-t)*Real.sin (x*t)-Real.cos (x*t))
  have h (t : ℝ) : HasDerivAt f (x^2*(2*(1-t)*Real.cos (x*t))) t := by
    have hi := hasDerivAt_id' t
    have ht := hi.const_mul x
    convert ((((hi.const_sub 1).const_mul x).mul ht.sin).sub ht.cos).const_mul 2 using 1
    ring
  have hc : Continuous (fun t : ℝ => x^2*(2*(1-t)*Real.cos (x*t))) := by fun_prop
  by_cases hx : x = 0
  · subst x
    simp only [zero_mul,Real.cos_zero,mul_one]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable ..),integral_id]
    simp [wave]
    norm_num
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [wave_sq, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hc.intervalIntegrable ..)]
  unfold f
  simp
  ring

end
end HeunSpectralTrees.Spatial
