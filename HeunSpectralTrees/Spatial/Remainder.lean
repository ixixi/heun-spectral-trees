module

public import HeunSpectralTrees.Spatial.Bounds
public import HeunSpectralTrees.Spatial.Schwarz
public import HeunSpectralTrees.Finite.HighDirection

@[expose] public section

/-! # Applying the spatial estimate to the two angular remainders -/

namespace HeunSpectralTrees.Spatial

open Real Phase Finite.High

noncomputable section

def rest (v : ℝ) (c : ℤ → ℂ) (n : ℤ) : ℂ :=
  if n=0 ∨ n=1 then 0 else c n * wave (-(n:ℝ)*(2*π*v))

theorem response_sum {x y : ℝ} (a b : ℝ) {c : ℤ → ℂ} {R S : ℂ}
    (hR : HasSum (rest x c) R) (hS : HasSum (rest (-y) c) S) :
    HasSum (action x y a b c) (weighted a b R S) := by
  have he : action x y a b c =
      (fun n => (a:ℂ)*rest x c n - (b:ℂ)*rest (-y) c n) := by
    funext n
    by_cases h : n=0 ∨ n=1
    · simp [rest,action,h]
    simp only [action,rest,h,ite_false,response,mul_neg,neg_mul,neg_neg]
    ring
  rw [he]
  exact (hR.mul_left (a:ℂ)).sub (hS.mul_left (b:ℂ))

theorem W_remainder {k : ℕ} (x : Sectors k) (a b : Choice k)
    (hj : a.j ≠ b.j) (t : ℝ) {c : ℤ → ℂ} {E : ℝ} {R S : ℂ}
    (hc : HasSum (fun n : ℤ => (n:ℝ)*((n:ℝ)-1)*‖c n‖^2) E)
    (hR : HasSum (rest (width x a.j t) c) R)
    (hS : HasSum (rest (-(width x b.j t)) c) S) :
    ‖weighted (a.l*x.weight a.j t) (b.l*x.weight b.j t) R S‖ ≤ W x a b t * Real.sqrt E :=
  action_bound (width_pos x a.j t) (width_pos x b.j t) (width_pair x a.j hj t)
    (c := c) hc (response_sum (a.amount x t) (b.amount x t) hR hS)

end
end HeunSpectralTrees.Spatial
