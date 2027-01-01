module

public import HeunSpectralTrees.Finite.HighTurn
public import HeunSpectralTrees.Finite.Winding

@[expose] public section

/-! # A common interpolation for adjacent pairs in different frames -/

namespace HeunSpectralTrees.Finite.High

open scoped ComplexConjugate Real

noncomputable section

variable {k : ℕ} (hk : 5 ≤ k)

def frameStep (k : ℕ) := Complex.exp ((↑(2*argument k) : ℂ)*Complex.I)

theorem nominal_minus :
    (nominal hk).minus =
      (↑(nominal hk).R:ℂ)*Complex.exp ((argument k:ℂ)*Complex.I) := by
  rw [Complex.exp_ofReal_mul_I]
  apply Complex.ext <;> simp [Pair.minus,nominal,Complex.mul_re,Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem nominal_plus :
    (nominal hk).plus =
      (↑(nominal hk).R:ℂ)*Complex.exp ((↑(-argument k):ℂ)*Complex.I) := by
  rw [Complex.exp_ofReal_mul_I]
  apply Complex.ext <;> simp [Pair.plus,nominal,Complex.mul_re,Complex.mul_im, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem nominal_ratio :
    (nominal hk).plus / (nominal hk).minus = (frameStep k)⁻¹ := by
  rw [nominal_plus,nominal_minus,mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr
    (nominal hk).posR.ne'),← Complex.exp_sub,frameStep,← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem nominal_rotate : frameStep k * (nominal hk).plus = (nominal hk).minus := by
  rw [nominal_plus,nominal_minus,frameStep,mul_left_comm,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem regular_turn :
    -((nominal hk).plus / (nominal hk).minus).arg = 2*π/((k:ℝ)+1) := by
  rw [nominal_ratio,frameStep,← Complex.exp_neg,← neg_mul,← Complex.ofReal_neg,
    Complex.exp_mul_I,Complex.arg_cos_add_sin_mul_I]
  · unfold argument
    ring
  · simp only [Set.mem_Ioc]
    constructor <;> linarith [Real.pi_pos,argument_pos k,argument_small hk]

variable {f : Fin (k+1) → ℂ} (hf : ∀ i, f i ≠ 0)
    (step : ∀ i, f (i+1) = f i*frameStep k)

def reference (f : Fin (k+1) → ℂ) (i : Fin (k+1)) :=
  (nominal hk).minus / f i

include hf in
theorem reference_minus (i : Fin (k+1)) : f i*reference hk f i = (nominal hk).minus :=
  mul_div_cancel₀ _ (hf i)

include hf step in
theorem reference_plus (i : Fin (k+1)) : f i*reference hk f (i+1) = (nominal hk).plus := by
  apply mul_left_cancel₀ (show frameStep k ≠ 0 from Complex.exp_ne_zero _)
  rw [← mul_assoc,mul_comm (frameStep k),← step,reference_minus hk hf,nominal_rotate]

include hf step in
theorem reference_total : ∑ i, turns (reference hk f) i = 2*π := by
  apply regular_sum
  intro i
  rw [turns,← mul_div_mul_left _ _ (hf i),reference_plus hk hf step,reference_minus hk hf,
    regular_turn]

def interpolate (V U : Fin (k+1) → ℂ) (t : ℝ) (i : Fin (k+1)) : ℂ :=
  V i+(t:ℂ)*(U i-V i)

include hf step in
theorem total_actual {U : Fin (k+1) → ℂ}
    (h : ∀ j, (nominal hk).Close (f j*U (j+1)) (f j*U j)) :
    ∑ i, turns U i = 2*π := by
  let V := reference hk f
  have hc : ∀ i, ContinuousOn (fun t => interpolate V U t i) (Set.Icc 0 1) := by
    intro i
    unfold interpolate
    fun_prop
  have ho : ∀ t ∈ Set.Icc 0 1, Clockwise (interpolate V U t) := by
    intro t ht j
    rw [← factor_orientation (hf j)]
    have he (i : Fin (k+1)) : f j * interpolate V U t i =
        f j * reference hk f i + (t:ℂ)*(f j*U i-f j*reference hk f i) := by
      unfold interpolate V
      ring
    rw [he,he,reference_plus hk hf step,reference_minus hk hf]
    exact ((h j).interpolate ht.1 ht.2).clockwise
  have ht := total_turn hc ho
  have hzero : interpolate V U 0 = V := by ext i; simp [interpolate]
  have hone : interpolate V U 1 = U := by ext i; simp [interpolate]
  rw [hone,hzero] at ht
  exact ht.trans (reference_total hk hf step)

end
end HeunSpectralTrees.Finite.High
