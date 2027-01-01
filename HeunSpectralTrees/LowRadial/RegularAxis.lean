module

public import HeunSpectralTrees.LowRadial.JointVelocity
public import HeunSpectralTrees.Geometry.Labelled

@[expose] public section

/-! # Regular axes and their invariance under common rescaling -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry LowContact.Motion
noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {γ : ℝ → ℂ} {W : ℂ}

structure RegularAxis (X : Fin (k+1) → ℂ) (γ : ℝ → ℂ) (W : ℂ) : Prop where
  start : γ 0 = 0
  inj : InjOn γ unit
  reg : ∀ s ∈ core, AnalyticAt ℝ γ s
  nz : ∀ s ∈ core, deriv γ s ≠ 0
  identity : ∀ s ∈ core, γ s * deriv γ s ^ k = W ^ k * (rootPolynomial X).eval (γ s)

theorem RegularAxis.ne_zero (h : RegularAxis X γ W) {s : ℝ} (hs : s ∈ core) : γ s ≠ 0 :=
  fun e => hs.1.ne' (h.inj (mem_Icc_of_Ioo hs) (show (0:ℝ) ∈ unit by simp [unit])
    (e.trans h.start.symm))

theorem RegularAxis.scale (h : RegularAxis X γ W) {b : ℂ} (hb : b ≠ 0) :
    RegularAxis (fun i => b * X i) (fun s => b * γ s) W := by
  have hd (s) (hs : s ∈ core) : deriv (fun s => b * γ s) s = b * deriv γ s :=
    ((h.reg _ hs).differentiableAt.hasDerivAt.const_mul b).deriv
  refine ⟨by rw [h.start,mul_zero],fun x hx y hy e => h.inj hx hy (mul_left_cancel₀ hb e),
    fun s hs => analyticAt_const.mul (h.reg s hs),?_,?_⟩
  · intro s hs
    rw [hd s hs]
    exact mul_ne_zero hb (h.nz s hs)
  · intro s hs
    rw [hd s hs,eval_rootPolynomial]
    simp only [← mul_sub,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,← eval_rootPolynomial]
    rw [mul_pow,pow_succ]
    linear_combination b ^ k * b * h.identity s hs

theorem RegularAxis.rephase (h : RegularAxis X γ W) {T : ℂ} (ht : T^k = W^k) :
    RegularAxis X γ T :=
  { h with identity := fun s hs => by rw [ht];exact h.identity s hs }

theorem RegularAxis.sheet (h : RegularAxis X γ W) {s : ℝ} (hs : s ∈ core) :
    (W / deriv γ s)^k = ratio X (γ s) := by
  have hn : (rootPolynomial X).eval (γ s) ≠ 0 := by
    intro e
    exact mul_ne_zero (h.ne_zero hs) (pow_ne_zero _ (h.nz _ hs))
      ((h.identity _ hs).trans (by rw [e,mul_zero]))
  rw [div_pow]
  unfold ratio poly
  rw [← eval_rootPolynomial]
  exact (div_eq_div_iff (pow_ne_zero _ (h.nz _ hs)) hn).mpr (h.identity _ hs).symm

end
end HeunSpectralTrees.LowRadial
