module

import Mathlib.Analysis.Calculus.Deriv.Pow
public import HeunSpectralTrees.Phase.DiskPolynomial
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! # Rational approximation centered at half a turn -/

namespace HeunSpectralTrees.Spatial

open Real

noncomputable section

def piHat : ℝ := 3927/1250

def cos12 (x : ℝ) :=
  1-x^2/2+x^4/24-x^6/720+x^8/40320-x^10/3628800+x^12/479001600

def sin11 (x : ℝ) := x-x^3/6+x^5/120-x^7/5040+x^9/362880-x^11/39916800

theorem cos12_deriv (x : ℝ) : HasDerivAt cos12 (-sin11 x) x := by
  have h := hasDerivAt_id' x
  convert (((((((hasDerivAt_const x (1:ℝ)).sub ((h.pow 2).div_const 2)).add
    ((h.pow 4).div_const 24)).sub ((h.pow 6).div_const 720)).add
    ((h.pow 8).div_const 40320)).sub ((h.pow 10).div_const 3628800)).add
    ((h.pow 12).div_const 479001600)) using 1
  · rfl
  unfold sin11
  ring

theorem sin11_deriv (x : ℝ) : HasDerivAt sin11 (cos12 x-x^12/479001600) x := by
  have h := hasDerivAt_id' x
  convert (((((h.sub ((h.pow 3).div_const 6)).add ((h.pow 5).div_const 120)).sub
    ((h.pow 7).div_const 5040)).add ((h.pow 9).div_const 362880)).sub
    ((h.pow 11).div_const 39916800)) using 1
  · rfl
  unfold cos12
  ring

theorem cos12_upper {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cos12 x - cos x := by
  apply Phase.propagate (f := fun y => cos12 y - cos y)
    (d := fun y => sin y - sin11 y) (by norm_num [cos12]) _ _ hx
  · intro y
    convert (cos12_deriv y).sub (hasDerivAt_cos y) using 1
    ring
  · exact fun y hy => Phase.sin11 hy

theorem sin13_upper {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ sin11 x + x^13/6227020800 - sin x := by
  apply Phase.propagate (f := fun y => sin11 y+y^13/6227020800-sin y)
    (d := fun y => cos12 y-cos y) (by norm_num [sin11]) _ _ hx
  · intro y
    convert ((sin11_deriv y).add (((hasDerivAt_id' y).pow 13).div_const
      6227020800)).sub (hasDerivAt_sin y) using 1
    ring
  · exact fun y hy => cos12_upper hy

theorem cos14_lower {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ cos x - (cos12 x - x^14/87178291200) := by
  apply Phase.propagate (f := fun y => cos y-(cos12 y-y^14/87178291200))
    (d := fun y => sin11 y+y^13/6227020800-sin y) (by norm_num [cos12]) _ _ hx
  · intro y
    convert (hasDerivAt_cos y).sub ((cos12_deriv y).sub (((hasDerivAt_id' y).pow
      14).div_const 87178291200)) using 1
    ring
  · exact fun y hy => sin13_upper hy

theorem cos12_error {x : ℝ} (hx : |x| ≤ piHat) :
    |cos x-cos12 x| ≤ 105/1000000 := by
  have h := cos14_lower (abs_nonneg x)
  have h' := cos12_upper (abs_nonneg x)
  have he : cos12 |x| = cos12 x := by
    rcases le_total 0 x with hh|hh
    · rw [abs_of_nonneg hh]
    · rw [abs_of_nonpos hh]
      unfold cos12
      ring
  rw [Real.cos_abs,he] at h h'
  have hv : |x|^14/87178291200 ≤ 105/1000000 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 14)
      (by norm_num)).trans (by norm_num [piHat])
  rw [abs_le]
  constructor <;> linarith

theorem sin11_error {x : ℝ} (hx : |x| ≤ piHat) :
    |sin x-sin11 x| ≤ 467/1000000 := by
  have h := sin13_upper (abs_nonneg x)
  have h' : 0 ≤ sin |x|-sin11 |x| := Phase.sin11 (abs_nonneg x)
  have hv : |x|^13/6227020800 ≤ 467/1000000 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 13)
      (by norm_num)).trans (by norm_num [piHat])
  have he : |sin x-sin11 x| = sin |x|-sin11 |x| := by
    rcases le_total 0 x with hh|hh
    · rw [abs_of_nonneg hh] at *
      exact abs_of_nonneg h'
    · have h₁ : sin11 (-x) = -sin11 x := by unfold sin11; ring
      rw [abs_of_nonpos hh,Real.sin_neg,h₁] at h' ⊢
      rw [abs_of_nonpos (by linarith : sin x-sin11 x ≤ 0)]
      ring
  rw [he]
  linarith

theorem piHat_bounds : π ≤ piHat ∧ |π-piHat| ≤ 1/100000 ∧ |π^2-piHat^2| ≤ 7/100000 := by
  unfold piHat
  have h := Real.pi_lt_d4
  have h' := Real.pi_gt_d6
  rw [abs_le,abs_le]
  constructor
  · linarith
  constructor
  · constructor <;> linarith
  · constructor <;> nlinarith

end
end HeunSpectralTrees.Spatial
