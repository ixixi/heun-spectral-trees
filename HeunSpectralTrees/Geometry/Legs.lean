module

public import HeunSpectralTrees.Geometry.Bypass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Geometry of the two legs of the shortcut -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

variable {d R : ℝ} {x y v : ℂ}

/-- Choose the sign of a perpendicular to the first arm to lie
in the closed forward half-plane of the second. -/
theorem bypass_vertex (hd : 0 < d) (x y : ℂ) :
    ∃ v : ℂ, ‖v‖ = 2*d*‖x‖ ∧ 0 ≤ x.re*v.re + x.im*v.im ∧
      0 ≤ y.re*v.re + y.im*v.im := by
  let v := ((2*d:ℝ):ℂ) * (Complex.I*x)
  have hv : ‖v‖ = 2*d*‖x‖ := by
    unfold v
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2*d),norm_mul,Complex.norm_I,one_mul]
  have hx : x.re*v.re + x.im*v.im = 0 := by
    simp only [v,Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.I_mul_re,Complex.I_mul_im]
    ring
  rcases le_total 0 (y.re*v.re+y.im*v.im) with h|h
  · exact ⟨v,hv,hx.ge,h⟩
  · exact ⟨-v,(norm_neg v).trans hv,by simp only [Complex.neg_re,Complex.neg_im]; linarith,
      by simp only [Complex.neg_re,Complex.neg_im]; linarith⟩

theorem bypass_speed (hx : ‖x‖ = R) (hv : ‖v‖ = 2*d*R)
    (hn : 0 ≤ x.re*v.re + x.im*v.im) :
    ‖x-v‖ ≤ (1+4*d^2)*R := by
  have hR := (norm_nonneg _).trans_eq hx
  have hs : ‖x-v‖^2 = ‖x‖^2 + ‖v‖^2 - 2*(x.re*v.re+x.im*v.im) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    ring
  rw [hx,hv] at hs
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [sq_nonneg (d * R),sq_nonneg (d^2 * R)]

theorem bypass_leg (hd' : d < 1/2)
    (hx : ‖x‖ = R) (hv : ‖v‖ = 2*d*R)
    (hn : 0 ≤ x.re*v.re + x.im*v.im) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    let r := ‖v + (u:ℂ)*(x-v)‖
    u*R ≤ r ∧ (1-u)*(2*d*R) ≤ r ∧ r ≤ R := by
  let r := ‖v + (u:ℂ)*(x-v)‖
  have hR := (norm_nonneg _).trans_eq hx
  have hs : r^2 = (u*‖x‖)^2 + ((1-u)*‖v‖)^2 +
      2*u*(1-u)*(x.re*v.re+x.im*v.im) := by
    unfold r
    simp only [mul_pow,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.sub_re,Complex.sub_im]
    ring
  rw [hx,hv] at hs
  have hu₁ := sub_nonneg.mpr hu'
  have hh : 0 ≤ 2*u*(1-u)*(x.re*v.re+x.im*v.im) :=
    mul_nonneg (by positivity) hn
  refine ⟨le_of_sq_le_sq (by linarith [sq_nonneg ((1-u)*(2*d*R))]) (norm_nonneg _),
    le_of_sq_le_sq (by linarith [sq_nonneg (u*R)]) (norm_nonneg _),?_⟩
  rw [show v+(u:ℂ)*(x-v) = (u:ℂ)*x + ((1-u:ℝ):ℂ)*v by push_cast; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hu,abs_of_nonneg hu₁,hx,hv]
  have h₂ : 2*d*R ≤ R := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h₂ hu₁]

end HeunSpectralTrees.Geometry
