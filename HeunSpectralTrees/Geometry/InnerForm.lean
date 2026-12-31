module

public import HeunSpectralTrees.Geometry.StarPrimitive
public import HeunSpectralTrees.Geometry.InnerArguments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The principal differential on the inner slit plane -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {z : ℂ}

def innerSlit : Set ℂ := {z | z-1 ∈ Complex.slitPlane}

theorem open_innerSlit : IsOpen innerSlit :=
  Complex.isOpen_slitPlane.preimage (continuous_id.sub (continuous_const (y := (1:ℂ))))

theorem star_innerSlit {r : ℝ} (hr : 0 < r) : StarConvex ℝ (1+(r:ℂ)) innerSlit := by
  intro w hw a b h₀ ha hb
  have he : a • (1+(r:ℂ)) + b • w - 1 = a • (r:ℂ) + b • (w-1) := by
    have hh : (a:ℂ)+b = 1 := by exact_mod_cast hb
    simp only [Complex.real_smul]
    rw [show (a:ℂ) * (1+(r:ℂ)) + b*w - 1 = a*(r:ℂ) + b*(w-1) + ((a:ℂ)+b-1) by ring,
      hh,sub_self,add_zero]
  change a • (1+(r:ℂ)) + b • w - 1 ∈ Complex.slitPlane
  rw [he]
  exact Complex.starConvex_ofReal_slitPlane hr hw h₀ ha hb

theorem innerSlit_sub (hz : z ∈ innerSlit) : z ∈ Complex.slitPlane := by
  rcases hz with h|h
  · left
    rw [Complex.sub_re,Complex.one_re] at h
    linarith
  · exact Or.inr (by simpa using h)

theorem innerSlit_inv (hz : z ∈ innerSlit) : 1-z⁻¹ ∈ Complex.slitPlane := by
  have hn := Complex.slitPlane_ne_zero (innerSlit_sub hz)
  rcases hz with h|h
  · rw [Complex.sub_re,Complex.one_re] at h
    rw [sub_eq_add_neg]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_neg,norm_inv]
    exact inv_lt_one_of_one_lt₀ ((sub_pos.mp h).trans_le (Complex.re_le_norm _))
  · right
    rw [Complex.sub_im,Complex.one_im,zero_sub,Complex.inv_im]
    have h₁ : z.im ≠ 0 := by simpa using h
    exact neg_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr h₁) ((Complex.normSq_pos.mpr hn).ne'))

def innerForm (k m : ℕ) (z : ℂ) :=
  (1-z⁻¹)^((k:ℂ)⁻¹) * z^((collisionExponent k m:ℂ)-1)

theorem innerForm_power (hk : 0 < k) (m : ℕ) (hz : z ≠ 0) :
    innerForm k m z ^ k = (z-1)/((X:Polynomial ℂ)^m).eval z := by
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have he : ((collisionExponent k m:ℂ)-1)*k = 1-(m:ℂ) := by
    unfold collisionExponent
    push_cast
    field_simp
    ring
  rw [innerForm,mul_pow,Complex.cpow_nat_inv_pow _ hk.ne',← Complex.cpow_mul_nat,he,
    Complex.cpow_sub _ _ hz,Complex.cpow_one,Complex.cpow_natCast,eval_pow,eval_X]
  field_simp

theorem innerForm_exact (k m : ℕ) : Complex.IsExactOn (innerForm k m) innerSlit := by
  apply star_primitive open_innerSlit (star_innerSlit zero_lt_one)
  intro z hz
  have h := innerSlit_sub hz
  have h₁ := (hasDerivAt_id' z).differentiableAt
  exact (((h₁.inv (Complex.slitPlane_ne_zero h)).const_sub 1).cpow_const
    (innerSlit_inv hz) |>.mul (h₁.cpow_const h)).differentiableWithinAt

theorem innerForm_flat (hk : 0 < k) {F : ℂ → ℂ}
    (hF : ∀ z ∈ innerSlit, HasDerivAt F (innerForm k m z) z) (hz : z ∈ innerSlit) :
    IsFlatAt (density k (X^m) 1) F z := by
  have hn := Complex.slitPlane_ne_zero (innerSlit_sub hz)
  have h₁ : ((X:Polynomial ℂ)^m).eval z ≠ 0 := by rw [eval_pow,eval_X]; exact pow_ne_zero _ hn
  have h₂ := div_ne_zero (Complex.slitPlane_ne_zero hz) h₁
  refine ⟨Real.rpow_pos_of_pos (norm_pos_iff.mpr h₂) _,?_,innerForm k m z,hF z hz,
    density_of_kth_power hk (innerForm_power hk m hn)⟩
  exact ((continuousAt_id.sub continuousAt_const).div
    ((X:Polynomial ℂ)^m).continuous.continuousAt h₁).norm.rpow_const (Or.inr (by positivity))

end HeunSpectralTrees.Geometry
