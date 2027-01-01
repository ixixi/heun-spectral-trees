module

public import HeunSpectralTrees.Finite.HighAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! # Differentiation of the polynomial correction -/

namespace HeunSpectralTrees.Finite.High

noncomputable section

def quadratic (a b c x : ℝ) : ℝ := a + b*x + c*x^2

theorem quadratic_derivative (a b c x : ℝ) :
    HasDerivAt (quadratic a b c) (b+2*c*x) x := by
  have q := (((hasDerivAt_id' x).const_mul b).const_add a).add
    (((hasDerivAt_id' x).pow 2).const_mul c)
  convert q using 1
  · rfl
  · norm_num; ring

def phi (P c₆ c₇ : ℝ) (p G H f₁ f₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  G x*f₁ (p x) + G x^2*f₂ (p x) + H x*(1-p x)*(P-p x)*(c₆+c₇*G x)

theorem phi_derivative {P c₆ c₇ x p' G' H' f₁' f₂' : ℝ} {p G H f₁ f₂ : ℝ → ℝ}
    (hp : HasDerivAt p p' x) (hG : HasDerivAt G G' x) (hH : HasDerivAt H H' x)
    (h₁ : HasDerivAt f₁ f₁' (p x)) (h₂ : HasDerivAt f₂ f₂' (p x)) :
    HasDerivAt (phi P c₆ c₇ p G H f₁ f₂)
      (phiDerivative P (p x) (G x) (H x) c₆ c₇ (f₁ (p x)) (f₂ (p x))
        f₁' f₂' p' G' H') x := by
  have q := ((hG.mul (h₁.comp x hp)).add ((hG.pow 2).mul (h₂.comp x hp))).add
    (((hH.mul (hp.const_sub 1)).mul (hp.const_sub P)).mul
      ((hG.const_mul c₇).const_add c₆))
  convert q using 1
  · rfl
  · unfold phiDerivative
    simp only [Function.comp_apply]
    norm_num
    ring

theorem phi_identity {P c₆ c₇ x f₁' f₂' ρ ζ u R F : ℝ} {p G H f₁ f₂ : ℝ → ℝ}
    (hp : HasDerivAt p (-(p x)^2*u) x)
    (hG : HasDerivAt G (-F) x) (hH : HasDerivAt H (-(1-p x)*H x) x)
    (h₁ : HasDerivAt f₁ f₁' (p x)) (h₂ : HasDerivAt f₂ f₂' (p x))
    (hR : 0 < R) (hpx : 0 < p x) (hu : 0 < u) (hF : F = R*u)
    (hζ : ζ = G x/R) (hHx : H x = R*ρ/p x) :
    -deriv (phi P c₆ c₇ p G H f₁ f₂) x/F =
      polynomial P (p x) (G x) (H x) c₆ c₇ (f₁ (p x)) (f₂ (p x)) f₁' f₂' ρ ζ u := by
  rw [(phi_derivative hp hG hH h₁ h₂).deriv]
  exact phi_derivative_ratio hR hpx hu hF hζ hHx rfl rfl rfl

end
end HeunSpectralTrees.Finite.High
