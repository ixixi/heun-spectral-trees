module

public import HeunSpectralTrees.Finite.BoxRadius

@[expose] public section

/-! # Lower bounds for the polynomial and the two nonnegative fractions -/

namespace HeunSpectralTrees.Finite.High.Datum

open HeunSpectralTrees.Finite.High.Interval

noncomputable section

variable (x : Datum)

def left := (x.f₁+x.p^2*x.z*x.f₁') + x.G*(2*x.f₂+x.p^2*x.z*x.f₂')
def q := x.ρ*((x.c.i:ℝ)/1000+(x.c.j:ℝ)/1000*x.G)
def regular := x.left-x.q*x.p*(x.r+x.y)+(x.c.j:ℝ)/1000*x.H*x.y*x.r
def extra := x.q*x.y^2*x.r
def err := (x.u-1/3)^2*(4/3-x.u)
def pos := B*(46766/100000)*C^2*x.p*x.t*x.err

theorem q_nonneg : 0 ≤ x.q := by
  have h := Coefficients.constants_bounds x.row
  have hi : 0 ≤ (x.c.i:ℝ) := by exact_mod_cast (show 0 ≤ x.c.i from h.2.2.1)
  have hj : 0 ≤ (x.c.j:ℝ) := by exact_mod_cast (show 0 ≤ x.c.j from h.2.2.2)
  have hG := x.bounds.hG
  exact mul_nonneg x.bounds.hρ (by positivity)

theorem extra_nonneg : 0 ≤ x.extra := mul_nonneg
  (mul_nonneg x.q_nonneg (sq_nonneg _)) x.bounds.hr

theorem pos_nonneg : 0 ≤ x.pos := by
  have he : 0 ≤ x.err := mul_nonneg (sq_nonneg _) (by linarith [x.bounds.hu'])
  have hp := x.dom.hp
  have ht := x.bounds.ht
  unfold pos B C
  positivity

theorem decomposition : x.poly+aLo*x.Lambda =
    x.regular+x.pos/x.D+x.extra/(x.p*x.u) := by
  unfold poly polynomial regular left extra q r y aLo Lambda pos err
  ring

namespace InBox

variable {x : Datum} {X : Box}

theorem hw (h : x.InBox X) : X.w.Covers (x.p^2*x.z) := by
  rw [pow_two]
  exact (h.hp.mul h.hp).mul h.hz

theorem hleft (h : x.InBox X) : (X.left x.c).Covers x.left := by
  have hf := Coefficients.polynomialPart_covers (mil x.c.a) (mil x.c.b) (mil x.c.c) h.hp h.hw 1
  have hg := Coefficients.polynomialPart_covers (mil x.c.e) (mil x.c.f) (mil x.c.g) h.hp h.hw 2
  rw [Int.cast_one,one_mul] at hf
  rw [Int.cast_ofNat] at hg
  exact hf.add (h.hG.mul hg)

theorem hq (h : x.InBox X) : (X.q x.c).Covers x.q :=
  h.hρ.mul ((mil x.c.i).add ((mil x.c.j).mul h.hG))

theorem hregular (h : x.InBox X) : (X.poly x.c).Covers x.regular :=
  (h.hleft.sub ((h.hq.mul h.hp).mul (h.hr.add h.hy))).add
    ((((mil x.c.j).mul h.hH).mul h.hy).mul h.hr)

theorem hextra (h : x.InBox X) : (X.extra x.c).Covers x.extra :=
  (h.hq.mul h.hy.sq).mul h.hr

theorem herr (h : x.InBox X) : X.err.Covers x.err := by
  have h1 : (rational 1 3).Covers (1/3) := by simpa using rational_covers 1 3 (by decide)
  have h4 : (rational 4 3).Covers (4/3) := by simpa using rational_covers 4 3 (by decide)
  exact (h.hu.sub h1).sq.mul (h4.sub h.hu)

theorem hpos (h : x.InBox X) : (X.pos x.c).Covers x.pos := by
  have ha : (rational 46766 100000).Covers (46766/100000) := by
    simpa using rational_covers 46766 100000 (by decide)
  exact ((((B_covers.mul ha).mul C_covers.sq).mul h.hp).mul h.ht).mul h.herr

theorem polynomial_bound (h : x.InBox X) :
    ((X.poly x.c).lo:ℝ) + Coefficients.positiveFraction (X.pos x.c) X.D +
      Coefficients.positiveFraction (X.extra x.c) (X.p*X.u) ≤
      (scale:ℝ)*(x.poly+aLo*x.Lambda) := by
  rw [x.decomposition,mul_add,mul_add]
  exact add_le_add (add_le_add h.hregular.1
    (Coefficients.positiveFraction_le h.hpos h.hD x.pos_nonneg x.dom.hD))
    (Coefficients.positiveFraction_le h.hextra (h.hp.mul h.hu) x.extra_nonneg
      (mul_pos x.dom.hp x.bounds.hu))

end InBox
end
end HeunSpectralTrees.Finite.High.Datum
