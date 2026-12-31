module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One-sided estimates for the disk containing the rotating averages. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase
open Real

theorem propagate {f d : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x, HasDerivAt f (d x) x) (hp : ∀ x, 0 ≤ x → 0 ≤ d x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg
    (convex_Ici _) (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y).deriv.symm ▸ hp y (interior_subset hy))
  exact h0.trans (hm (Set.self_mem_Ici) hx hx)

theorem cos4 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (1 - x^2/2 + x^4/24) - cos x := by
  refine propagate (f := fun x => (1 - x^2/2 + x^4/24) - cos x)
    (d := fun x => sin x - (x - x^3/6)) (by norm_num) ?_ ?_ hx
  · intro x
    convert (((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (hasDerivAt_cos x) using 1
    ring
  · intro x hx
    exact by linarith [Real.sin_ge_sub_cube hx]

theorem sin5 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (x - x^3/6 + x^5/120) - sin x := by
  refine propagate (f := fun x => (x - x^3/6 + x^5/120) - sin x)
    (d := fun x => (1 - x^2/2 + x^4/24) - cos x) (by norm_num) ?_ ?_ hx
  · intro x
    convert (((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (hasDerivAt_sin x) using 1
    ring
  · intro x hx
    exact cos4 hx

theorem cos6 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720) := by
  refine propagate (f := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720))
    (d := fun x => (x - x^3/6 + x^5/120) - sin x) (by norm_num) ?_ ?_ hx
  · intro x
    convert (hasDerivAt_cos x).sub ((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)) using 1
    ring
  · intro x hx
    exact sin5 hx

theorem sin7 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sin x - (x - x^3/6 + x^5/120 - x^7/5040) := by
  refine propagate (f := fun x => sin x - (x - x^3/6 + x^5/120 - x^7/5040))
    (d := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720)) (by norm_num) ?_ ?_ hx
  · intro x
    convert (hasDerivAt_sin x).sub ((((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040)) using 1
    ring
  · intro x hx
    exact cos6 hx

theorem cos8 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x := by
  refine propagate (f := fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x)
    (d := fun x => sin x - (x - x^3/6 + x^5/120 - x^7/5040)) (by norm_num) ?_ ?_ hx
  · intro x
    convert (((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)).add (((hasDerivAt_id' x).pow 8).div_const 40320)).sub (hasDerivAt_cos x) using 1
    ring
  · intro x hx
    exact sin7 hx

theorem sin9 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x := by
  refine propagate (f := fun x => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x)
    (d := fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x) (by norm_num) ?_ ?_ hx
  · intro x
    convert (((((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040)).add (((hasDerivAt_id' x).pow 9).div_const 362880)).sub (hasDerivAt_sin x) using 1
    ring
  · intro x hx
    exact cos8 hx

theorem cos10 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800) := by
  refine propagate (f := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800))
    (d := fun x => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x) (by norm_num) ?_ ?_ hx
  · intro x
    convert (hasDerivAt_cos x).sub ((((((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 2)).add (((hasDerivAt_id' x).pow 4).div_const 24)).sub (((hasDerivAt_id' x).pow 6).div_const 720)).add (((hasDerivAt_id' x).pow 8).div_const 40320)).sub (((hasDerivAt_id' x).pow 10).div_const 3628800)) using 1
    ring
  · intro x hx
    exact sin9 hx

theorem sin11 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800) := by
  refine propagate (f := fun x => sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800))
    (d := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800)) (by norm_num) ?_ ?_ hx
  · intro x
    convert (hasDerivAt_sin x).sub ((((((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)).add (((hasDerivAt_id' x).pow 5).div_const 120)).sub (((hasDerivAt_id' x).pow 7).div_const 5040)).add (((hasDerivAt_id' x).pow 9).div_const 362880)).sub (((hasDerivAt_id' x).pow 11).div_const 39916800)) using 1
    ring
  · intro x hx
    exact cos10 hx

theorem diskPolynomial {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 25) :
    0 ≤ 1981/40000 - z/50 + 43*z^2/18000 - 37*z^3/504000 + z^4/864000 -
      31*z^5/1995840000 := by
  have hd : 0 ≤ 25-z := sub_nonneg.mpr hu
  calc
    0 ≤ 12225289/38500000000 + 125729*z/3080000000 +
        (z-27/5)^2 * (402593/3080000000 + 49319*(25-z)/792000000 +
        z^2 * (6001/9979200000 + 31*(25-z)/1995840000)) := by positivity
    _ = _ := by ring

theorem diskTrig {x : ℝ} (hx : 0 ≤ x) (h5 : x ≤ 5) :
    2*(1-cos x) - 2*(31/100)*x*sin x ≤ ((29/40)^2-(31/100)^2)*x^2 := by
  have h := diskPolynomial (sq_nonneg x) (by nlinarith)
  linarith only [cos10 hx, mul_nonneg hx (sin11 hx), mul_nonneg (sq_nonneg x) h]

end HeunSpectralTrees.Phase
