module

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Alternating polynomial bounds for the target sine factors -/

namespace HeunSpectralTrees.Finite.High

open Set

noncomputable section

private theorem from_zero {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hz : f 0 = 0) (hp : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hn := monotoneOn_of_hasDerivWithinAt_nonneg
    (f := f) (f' := f') (convex_Ici (0:ℝ))
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => hp t (interior_subset ht))
  exact hz.ge.trans (hn self_mem_Ici (mem_Ici.mpr hx) hx)

theorem cos_lower2 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.cos x-(1-x^2/2) := by
  refine from_zero (f := fun t => Real.cos t-(1-t^2/2))
    (f' := fun t => t-Real.sin t) ?_ (by norm_num)
    (fun t ht => sub_nonneg.mpr (Real.sin_le ht)) hx
  intro t
  convert (Real.hasDerivAt_cos t).sub ((((hasDerivAt_id' t).pow 2).div_const 2).const_sub 1)
    using 1
  norm_num
  ring

theorem sin_lower3 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.sin x-(x-x^3/6) := by
  refine from_zero (f := fun t => Real.sin t-(t-t^3/6))
    (f' := fun t => Real.cos t-(1-t^2/2)) ?_ (by norm_num) cos_lower2 hx
  intro t
  have h := hasDerivAt_id' t
  convert (Real.hasDerivAt_sin t).fun_sub (h.fun_sub ((h.pow 3).div_const 6)) using 1
  norm_num
  ring

theorem cos_upper4 (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (1-x^2/2+x^4/24)-Real.cos x := by
  refine from_zero (f := fun t => (1-t^2/2+t^4/24)-Real.cos t)
    (f' := fun t => Real.sin t-(t-t^3/6)) ?_ (by norm_num) sin_lower3 hx
  intro t
  have h := hasDerivAt_id' t
  convert (((h.pow 2).div_const 2).const_sub 1 |>.fun_add
    ((h.pow 4).div_const 24)).fun_sub (Real.hasDerivAt_cos t) using 1
  norm_num
  ring

theorem sin_upper5 (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (x-x^3/6+x^5/120)-Real.sin x := by
  refine from_zero (f := fun t => (t-t^3/6+t^5/120)-Real.sin t)
    (f' := fun t => (1-t^2/2+t^4/24)-Real.cos t) ?_ (by norm_num) cos_upper4 hx
  intro t
  have h := hasDerivAt_id' t
  convert ((h.fun_sub ((h.pow 3).div_const 6)).fun_add
    ((h.pow 5).div_const 120)).fun_sub (Real.hasDerivAt_sin t) using 1
  norm_num
  ring

theorem cos_lower6 (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ Real.cos x-(1-x^2/2+x^4/24-x^6/720) := by
  refine from_zero (f := fun t => Real.cos t-(1-t^2/2+t^4/24-t^6/720))
    (f' := fun t => (t-t^3/6+t^5/120)-Real.sin t) ?_ (by norm_num) sin_upper5 hx
  intro t
  have h := hasDerivAt_id' t
  convert (Real.hasDerivAt_cos t).fun_sub
    (((((h.pow 2).div_const 2).const_sub 1).fun_add
      ((h.pow 4).div_const 24)).fun_sub ((h.pow 6).div_const 720)) using 1
  norm_num
  ring

theorem sin_lower7 (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ Real.sin x-(x-x^3/6+x^5/120-x^7/5040) := by
  refine from_zero (f := fun t => Real.sin t-(t-t^3/6+t^5/120-t^7/5040))
    (f' := fun t => Real.cos t-(1-t^2/2+t^4/24-t^6/720)) ?_ (by norm_num) cos_lower6 hx
  intro t
  have h := hasDerivAt_id' t
  convert (Real.hasDerivAt_sin t).fun_sub
    (((h.fun_sub ((h.pow 3).div_const 6)).fun_add
      ((h.pow 5).div_const 120)).fun_sub ((h.pow 7).div_const 5040)) using 1
  norm_num
  ring

def sincLower (x : ℝ) := 1-x^2/6+x^4/120-x^6/5040

theorem sinc_lower {x : ℝ} (hx : 0 < x) : sincLower x ≤ Real.sin x/x := by
  rw [le_div_iff₀ hx]
  unfold sincLower
  linarith only [sin_lower7 x hx.le]

end
end HeunSpectralTrees.Finite.High
