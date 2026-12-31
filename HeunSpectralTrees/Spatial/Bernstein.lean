module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Positivity of the cubic and quartic expressions on a cell

The binomial factors are folded into the coefficients.
-/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Spatial

def lin (a b u v : ℝ) := a*u + b*v
def quad (a b c u v : ℝ) := a*u^2 + b*(u*v) + c*v^2
def cube (a b c d u v : ℝ) := a*u^3 + b*(u^2*v) + c*(u*v^2) + d*v^3
def quart (a b c d e u v : ℝ) :=
  a*u^4 + b*(u^3*v) + c*(u^2*v^2) + d*(u*v^3) + e*v^4

variable {a b c d e a' b' c' d' e' u v : ℝ}

theorem cube_mono (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : a ≤ a') (hb : b ≤ b')
    (hc : c ≤ c') (hd : d ≤ d') :
    cube a b c d u v ≤ cube a' b' c' d' u v :=
  add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (by positivity))
    (mul_le_mul_of_nonneg_right hb (by positivity))) (mul_le_mul_of_nonneg_right hc
    (by positivity))) (mul_le_mul_of_nonneg_right hd (by positivity))

theorem quart_mono (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : a ≤ a') (hb : b ≤ b')
    (hc : c ≤ c') (hd : d ≤ d') (he : e ≤ e') :
    quart a b c d e u v ≤ quart a' b' c' d' e' u v :=
  add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right ha (by positivity))
    (mul_le_mul_of_nonneg_right hb (by positivity))) (mul_le_mul_of_nonneg_right hc
    (by positivity))) (mul_le_mul_of_nonneg_right hd (by positivity)))
    (mul_le_mul_of_nonneg_right he (by positivity))

theorem quad_mul_quad (a b c x y z u v : ℝ) :
    quad a b c u v * quad x y z u v =
      quart (a*x) (a*y+b*x) (a*z+b*y+c*x) (b*z+c*y) (c*z) u v := by
  unfold quad quart
  ring

theorem lin_mul_cube (x y a b c d u v : ℝ) :
    lin x y u v * cube a b c d u v =
      quart (x*a) (x*b+y*a) (x*c+y*b) (x*d+y*c) (y*d) u v := by
  unfold lin cube quart
  ring

theorem scale_cube (x a b c d u v : ℝ) :
    x * cube a b c d u v = cube (x*a) (x*b) (x*c) (x*d) u v := by
  unfold cube
  ring

theorem add_cube (a b c d x y z w u v : ℝ) :
    cube a b c d u v + cube x y z w u v =
      cube (a+x) (b+y) (c+z) (d+w) u v := by
  unfold cube
  ring

theorem lin_cube (h : u+v=1) (a b : ℝ) :
    lin a b u v = cube a (2*a+b) (a+2*b) b u v := by
  calc
    _ = lin a b u v * (u+v)^2 := by rw [h]; ring
    _ = _ := by unfold lin cube; ring

theorem lin_sq_cube (h : u+v=1) (a b : ℝ) :
    lin a b u v ^ 2 = cube (a^2) (a^2+2*a*b) (2*a*b+b^2) (b^2) u v := by
  calc
    _ = lin a b u v ^ 2 * (u+v) := by rw [h]; ring
    _ = _ := by unfold lin cube; ring

theorem cube_quart (h : u+v=1) (a b c d : ℝ) :
    cube a b c d u v = quart a (a+b) (b+c) (c+d) d u v := by
  calc
    _ = cube a b c d u v * (u+v) := by rw [h]; ring
    _ = _ := by unfold cube quart; ring

theorem lin_quart (h : u+v=1) (a b : ℝ) :
    lin a b u v = quart a (3*a+b) (3*a+3*b) (a+3*b) b u v := by
  calc
    _ = lin a b u v * (u+v)^3 := by rw [h]; ring
    _ = _ := by unfold lin quart; ring

theorem lin_sub (h : u+v=1) (a b x y : ℝ) :
    a - b*lin x y u v = lin (a-b*x) (a-b*y) u v := by
  calc
    _ = a * (u+v) - b*lin x y u v := by rw [h, mul_one]
    _ = _ := by unfold lin; ring

end HeunSpectralTrees.Spatial
