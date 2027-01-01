module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Scalar inequalities underlying the pointwise estimate in §8

All scales are exact rationals. In particular the strict denominator
inequality for the second square completion does not require subdivision.
-/

namespace HeunSpectralTrees.Finite.High

noncomputable section

def B : ℝ := 23/10
def J : ℝ := 13/25
def C : ℝ := 907/500

def denom (R ρ d G ν : ℝ) : ℝ :=
  B + J*R^2*(1-ρ/2) + d*G*(2-3/2*ν)

def quad (b F : ℝ) : ℝ := C^2*b^2*F/4
def r₂ (R ρ d G ν b F : ℝ) : ℝ := (J*R)^2 * quad b F / denom R ρ d G ν

theorem denom_lower {R ρ d G ν : ℝ} (hρ : ρ ≤ 1) (hd : 0 ≤ d)
    (hG : 0 ≤ G) (hν : ν ≤ 1) :
    B + J*R^2/2 ≤ denom R ρ d G ν := by
  have ha : 0 ≤ d*G*(2-3/2*ν) := mul_nonneg (mul_nonneg hd hG) (by linarith)
  have hb : 0 ≤ J*R^2 := mul_nonneg (by unfold J; norm_num) (sq_nonneg _)
  unfold denom
  nlinarith [mul_nonneg hb (sub_nonneg.mpr hρ)]

theorem denom_pos {R ρ d G ν : ℝ} (hρ : ρ ≤ 1) (hd : 0 ≤ d)
    (hG : 0 ≤ G) (hν : ν ≤ 1) :
    0 < denom R ρ d G ν := by
  refine lt_of_lt_of_le ?_ (denom_lower hρ hd hG hν)
  unfold B J
  positivity

theorem ratio_bound {R ρ d G ν : ℝ} (hρ : ρ ≤ 1) (hd : 0 ≤ d)
    (hG : 0 ≤ G) (hν : ν ≤ 1) :
    R / denom R ρ d G ν < 647/1000 := by
  have h₁ := denom_lower (R := R) hρ hd hG hν
  apply (div_lt_iff₀ (denom_pos hρ hd hG hν)).mpr
  unfold B J at h₁
  nlinarith [sq_nonneg (R - (25000:ℝ)/8411)]

theorem r₂_strict {R ρ d G ν b F : ℝ} (hρ : ρ ≤ 1) (hd : 33/20 ≤ d)
    (hG : 0 ≤ G) (hν : ν ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 6/5) (hF : F ≤ 1) :
    r₂ R ρ d G ν b F < d := by
  have hd' : 0 ≤ d := by linarith
  have h₁ := denom_lower (R := R) hρ hd' hG hν
  have h₂ := denom_pos (R := R) hρ hd' hG hν
  have hq : quad b F ≤ C^2*(6/5)^2/4 := by
    unfold quad
    have hb₂ : b^2 ≤ (6/5:ℝ)^2 := by nlinarith
    have h := mul_le_mul_of_nonneg_left
      (show b^2*F ≤ (6/5:ℝ)^2 by nlinarith [mul_le_mul_of_nonneg_left hF (sq_nonneg b)])
      (sq_nonneg C)
    linarith
  apply (div_lt_iff₀ h₂).mpr
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hq (sq_nonneg _)) ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul hd h₁ (by unfold B J; positivity) hd')
  unfold B C J
  nlinarith [sq_nonneg R]

theorem upper_square (a b t : ℝ) (hb : 0 < b) :
    a*t - b*t^2 ≤ a^2 / (4*b) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - 2*b*t)]

theorem loss_identity (u : ℝ) :
    4/27 - u*(1-u)^2 = (u-1/3)^2 * (4/3-u) := by ring

theorem loss_nonneg (u : ℝ) (hu : u ≤ 1) :
    0 ≤ 4/27 - u*(1-u)^2 := by
  rw [loss_identity]
  exact mul_nonneg (sq_nonneg _) (by linarith)

/-- The factor G in the second identity is essential when grouping
the derivative of G f₁ + G² f₂. -/
theorem derivative_ratios {R G u F ζ p p' : ℝ} (hR : 0 < R) (hu : 0 < u)
    (hF : F = R*u) (hζ : ζ = G/R) (hp : p' = -p^2*u) :
    p'/F = -p^2/R ∧ G*p'/F = -p^2*ζ := by
  subst F ζ p'
  constructor <;> field_simp <;> ring

def polynomial (P p G H c₆ c₇ f₁ f₂ f₁' f₂' ρ ζ u : ℝ) : ℝ :=
  (f₁ + p^2*ζ*f₁') + G*(2*f₂+p^2*ζ*f₂') +
    ρ*(c₆+c₇*G)*((1-p)^2*(P-p)/(p*u)-p*((P-p)+(1-p))) + c₇*H*(1-p)*(P-p)

def phiDerivative (P p G H c₆ c₇ f₁ f₂ f₁' f₂' p' G' H' : ℝ) : ℝ :=
  G'*f₁ + G*f₁'*p' + 2*G*G'*f₂ + G^2*f₂'*p' +
    H'*(1-p)*(P-p)*(c₆+c₇*G) - H*p'*((P-p)+(1-p))*(c₆+c₇*G) +
    H*(1-p)*(P-p)*c₇*G'

theorem phi_derivative_ratio {P p G H c₆ c₇ f₁ f₂ f₁' f₂' ρ ζ u R F p' G' H' : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hu : 0 < u) (hF : F = R*u)
    (hζ : ζ = G/R) (hH : H = R*ρ/p)
    (hp' : p' = -p^2*u) (hG' : G' = -F) (hH' : H' = -(1-p)*H) :
    -phiDerivative P p G H c₆ c₇ f₁ f₂ f₁' f₂' p' G' H'/F =
      polynomial P p G H c₆ c₇ f₁ f₂ f₁' f₂' ρ ζ u := by
  subst p' G' H' F ζ H
  unfold phiDerivative polynomial
  field_simp
  ring

end
end HeunSpectralTrees.Finite.High
