module

public import HeunSpectralTrees.Spatial.Bernstein
public import Mathlib.Tactic.LinearCombination

/-! # Lower bound on the negative slope of a cubic on a cell -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Spatial

def negSlope (a b c f u v : ℝ) :=
  quad (3*a-b) (2*(b-c)) (c-3*f) u v

def slopeCheck (s e x y h i a b c f : ℤ) : Bool :=
  let p := 230*s^2 + 26*x*(2*x-h) + 100*e*min x s
  let q := 460*s^2 + 26*(x*(2*y-i)+y*(2*x-h)) + 100*e*(min x s + min y s)
  let r := 230*s^2 + 26*y*(2*y-i) + 100*e*min y s
  let l := 3*a-b
  let m := 2*(b-c)
  let n := c-3*f
  let j := 100*s*(y-x)
  decide (j*h ≤ p*l ∧ j*(3*h+i) ≤ p*m+q*l ∧ j*(3*h+3*i) ≤ p*n+q*m+r*l ∧
    j*(h+3*i) ≤ q*n+r*m ∧ j*i ≤ r*n)

def scaledQ (s e x h m : ℝ) := 230*s^2 + 26*x*(2*x-h) + 100*e*m

theorem scaledQ_expand (s e x y h i m n : ℝ) {u v : ℝ} (hw : u+v=1) :
    scaledQ s e (lin x y u v) (lin h i u v) (lin m n u v) =
    quad (scaledQ s e x h m) (460*s^2 + 26*(x*(2*y-i)+y*(2*x-h)) + 100*e*(m+n))
      (scaledQ s e y i n) u v := by
  unfold scaledQ lin quad
  linear_combination -(230*s^2*(u+v+1)+100*e*(m*u+n*v)) * hw

theorem slope_sound (s e x y h i a b c f : ℤ) (hz : slopeCheck s e x y h i a b c f)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u+v=1) :
    100*(s:ℝ)*(y-(x:ℝ))*lin h i u v ≤
      scaledQ s e (lin x y u v) (lin h i u v) (lin (min x s) (min y s) u v) *
        negSlope a b c f u v := by
  simp only [slopeCheck, decide_eq_true_eq] at hz
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hz
  rw [negSlope, scaledQ_expand _ _ _ _ _ _ _ _ hw, quad_mul_quad, lin_quart hw]
  have hs (t p q r j l : ℝ) :
      t*quart p q r j l u v = quart (t*p) (t*q) (t*r) (t*j) (t*l) u v := by
    unfold quart
    ring
  rw [hs, scaledQ, scaledQ]
  apply quart_mono hu hv
  all_goals exact_mod_cast (by assumption)

end HeunSpectralTrees.Spatial
