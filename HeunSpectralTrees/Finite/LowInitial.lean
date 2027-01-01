module

public import HeunSpectralTrees.Finite.LowContinuous

@[expose] public section

/-! # Each initial turn is the angle of the regular polygon -/

namespace HeunSpectralTrees.Finite.Low

open Set MeasureTheory LowRadial LowContact.Motion
open scoped Real

noncomputable section

variable {k : ℕ} {ℓ : Fin (k+1) → ℝ} {X : ℝ → Fin (k+1) → ℂ}
    {g : ℝ → Fin (k+1) → ℝ → ℂ}

theorem regular_complex (i : Fin (k+1)) :
    Complex.exp (regular k i) / Complex.exp (regular k (i+1)) =
    Complex.exp ((↑(-(2*π/((k:ℝ)+1))) : ℂ)*Complex.I) := by
  rw [← Complex.exp_sub]
  have he : regular k i - regular k (i+1) =
      (↑(-(2*π/((k:ℝ)+1))) : ℂ)*Complex.I + jump i := by
    apply Complex.ext
    · rw [Complex.sub_re,Complex.add_re,Complex.mul_I_re,Complex.ofReal_im]
      unfold jump
      split_ifs <;> simp [regular]
    have hv := gap_regular k i
    unfold LowRadial.gap at hv
    simp only [Complex.sub_im,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,jump_im]
    linarith
  rw [he,Complex.exp_add,jump_exp,mul_one]

theorem initial_turns (hk : 1 < k)
    (hx : ∀ j, X 0 j = Complex.exp (regular k j))
    {r : ℝ → ℝ} (hs : ∀ j, ∀ s ∈ core, g 0 j s = X 0 j * (r s:ℂ))
    (h : Clockwise (axisValue ℓ g 0)) (i : Fin (k+1)) :
    turns (axisValue ℓ g 0) i = 2*π/((k:ℝ)+1) := by
  let w := ∫ s in core, (1:ℂ)/(r s:ℂ)
  have hv (j) : axisValue ℓ g 0 j = w / Complex.exp (regular k j) := by
    simp only [axisValue,sub_zero,zero_mul,add_zero,Complex.ofReal_one,one_mul]
    unfold w
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro s hs'
    simp [hs _ s hs',hx,mul_comm,div_eq_mul_inv]
  have hn : w ≠ 0 := by
    intro he
    apply h.nz i
    rw [hv i,he,zero_div]
  rw [turns,hv,hv,div_div_div_comm,div_self hn,one_div,inv_div,regular_complex,
    Complex.arg_exp_mul_I]
  apply neg_injective
  rw [neg_neg,toIocMod_eq_self]
  have hr : (1:ℝ) < k := by exact_mod_cast hk
  have ht : 2*π/((k:ℝ)+1) < π := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hm : 0 < 2*π/((k:ℝ)+1) := by positivity
  constructor <;> linarith

end
end HeunSpectralTrees.Finite.Low
