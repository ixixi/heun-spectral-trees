module

public import HeunSpectralTrees.Finite.HighVirial
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-! # The first-mode phase drops out of the energy correction -/

namespace HeunSpectralTrees.Finite.High

open scoped ComplexConjugate

noncomputable section

variable {k : ℕ}

def Profile.sigma (y : Profile k) := C*y.p*y.u*(1-y.u)

theorem Profile.sigma_eq (y : Profile k) : y.R*y.sigma = C*y.F*y.b := by
  have hb : y.p*(1-y.u) = y.b := by
    unfold u
    have := y.hp
    field_simp
    ring
  unfold sigma F
  linarith only [congrArg (fun z => C*y.R*y.u*z) hb]

theorem Profile.sigma_nonneg (y : Profile k) : 0 ≤ y.sigma := by
  apply nonneg_of_mul_nonneg_right _ y.hR
  rw [y.sigma_eq]
  exact mul_nonneg (mul_nonneg (by unfold C; norm_num) y.hF.le) y.hb.le

def work (m res : ℝ → ℂ) (x : ℝ) := (conj (m x)*res x).re

theorem mode_deriv {m res : ℝ → ℂ} {x v : ℝ}
    (hm : HasDerivAt m (-Complex.I*(v:ℂ)*m x+res x) x) :
    HasDerivAt (fun t => ‖m t‖^2) (2*work m res x) x := by
  have h := hm.norm_sq
  rw [Complex.inner] at h
  convert h using 1
  unfold work
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.I_im,
    Complex.I_re,Complex.add_re,Complex.add_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.neg_re,Complex.neg_im]
  ring

theorem mode_size {m : ℝ → ℂ} {A E : ℝ → ℝ} {x : ℝ}
    (hE : 0 ≤ E x) (hm : ‖m x‖^2 ≤ A x+E x/2) :
    ‖m x‖ ≤ size A E x := by
  apply Real.le_sqrt_of_sq_le
  linarith only [hm,hE]

theorem mode_work (y : Profile k) {m res : ℝ → ℂ} {A E : ℝ → ℝ} {x : ℝ}
    (hE : 0 ≤ E x) (hm : ‖m x‖^2 ≤ A x+E x/2)
    (hres : ‖res x‖ ≤ y.sigma*Real.sqrt (E x)) :
    -(C*y.F*y.b*size A E x*Real.sqrt (E x)) ≤ y.R*work m res x := by
  have h₁ := (neg_le_abs _).trans (Complex.abs_re_le_norm (conj (m x)*res x))
  rw [norm_mul,RCLike.norm_conj] at h₁
  have h₂ := mul_le_mul (mode_size hE hm) hres (norm_nonneg _)
    (show 0 ≤ size A E x from Real.sqrt_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans h₂) y.hR.le
  unfold work
  rw [← y.sigma_eq]
  linarith only [h₃]

end
end HeunSpectralTrees.Finite.High
