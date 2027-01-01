module

public import HeunSpectralTrees.Finite.HighWidth
public import HeunSpectralTrees.Phase.Profile

@[expose] public section

/-! # The velocity trace at a chosen seam -/

namespace HeunSpectralTrees.Finite.High

open Set
open scoped Real

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)}

/-- The sector j is on the positive side and l on the negative side. -/
structure Trace (x : Sectors k) (j l : Fin (k+1)) where
  v : ℝ → ℝ → ℝ
  transport : ∀ t, Phase.Transport (v t) (x.b t) (x.p t-x.b t)
  plus : ∀ t, ∀ y ∈ Icc (0:ℝ) 1, v t (2*π*Phase.width x j t*y) =
    x.slope j t*(2*π*Phase.width x j t*y)
  minus : ∀ t, ∀ y ∈ Icc (0:ℝ) 1, v t (2*π*(-Phase.width x l t)*y) =
    x.slope l t*(2*π*(-Phase.width x l t)*y)

theorem linear_of_slope {f : ℝ → ℝ} {a s : ℝ}
    (h : ∀ y ∈ Icc (0:ℝ) 1, f (a*y) = s*(a*y)) : Phase.LinearArc f a := by
  have h₀ := h 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := h 1 (right_mem_Icc.mpr zero_le_one)
  rw [mul_zero,mul_zero] at h₀
  rw [mul_one] at h₁
  intro y hy
  rw [h y hy,h₀,h₁]
  ring

theorem Trace.linear_plus (v : Trace x j l) (t : ℝ) :
    Phase.LinearArc (v.v t) (2*π*Phase.width x j t) :=
  linear_of_slope (v.plus t)

theorem Trace.linear_minus (v : Trace x j l) (t : ℝ) :
    Phase.LinearArc (v.v t) (2*π*(-Phase.width x l t)) :=
  linear_of_slope (v.minus t)

end HeunSpectralTrees.Finite.High
