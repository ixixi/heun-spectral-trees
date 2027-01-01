module

public import HeunSpectralTrees.Finite.BoxCalculation

@[expose] public section

/-! # Named intermediate quantities of the integer checker

The equivalence below is by definitional equality. Splitting the
expression here lets the interval proofs refer to one stage at a time.
-/

namespace HeunSpectralTrees.Finite.High.Box

open Interval

variable (X : Box) (c : Coefficients)

def y := point 1-X.p
def r' := c.pRange-X.p
def r : Interval := ⟨max 0 (X.r' c).lo, (X.r' c).hi⟩
def ρ' := point 1-X.p*(point 1-X.z)
def ρ := X.ρ'.unit
def t₁ := point 1-X.p*(point 1-c.invN-X.z)
def t₂ := X.ρ+X.p*c.invN
def t : Interval :=
  ⟨max (max (X.t₁ c).lo c.invN.lo) (X.t₂ c).lo,min (X.t₁ c).hi (X.t₂ c).hi⟩
def xp := X.D*X.p
def cap := 100*scale
def rl := min cap (X.xp.lo*scale/(X.t c).hi)
def bounded := decide (0 < (X.t c).lo ∧ X.xp.hi*scale ≤ (X.t c).lo*cap)
def R : Interval :=
  ⟨X.rl c, if X.bounded c then ceilDiv (X.xp.hi*scale) (X.t c).lo else cap⟩
def G' := X.R c * X.z
def G : Interval :=
  ⟨max 0 (X.G' c).lo, if X.bounded c then min (X.G' c).hi X.D.hi else X.D.hi⟩
def H := if 0 < (X.t c).lo ∧ 0 < c.j then (X.D*X.ρ/X.t c).unit else ⟨0,scale⟩
def u := X.z*X.v
def F := X.G c*X.v
def b := X.p*(point 1-X.u)
def W := rational 1526*X.p*X.D
def g := point 1-rational 500*X.ρ
def Y := rational 2300+rational 520*(X.R c).square*X.g+
  rational c.d*X.G c*(point 2-rational 1500*X.v)
def U := if X.p.hi ≤ 1050*scale/1000 ∧ c.U = 837 then rational 823 else rational c.U
def V₀ := rational 1450
def pi := rational 3141593 1000000
def V := if 0 < X.p.lo then V₀.bot ((point 1).top (point 2*pi*(c.pRange-point 1)/X.p))
  else V₀
def L := pi*X.b*X.U c
def M := rational 1814*(point 1-X.u)*X.t c
def MC := top (X.L c+rational 785*X.M c) (rational 2 3*X.L c+rational 1092*X.M c)
def mixed := rational 1814*X.b*X.W/point 2
def quad := (rational 1814*X.b).square*X.F c/point 4
def iy : Interval := ⟨0,ceilDiv (scale*scale) (X.Y c).lo⟩
def sy₀ : Interval := ⟨0,(rational 647).hi⟩
def ty₀ : Interval := ⟨0,(point 1/(rational 520*X.g)).hi⟩
def sy₁ := if scale < X.rl c then sy₀.bot (point 1/(rational 520*X.g*X.R c)) else sy₀
def sy := if X.bounded c then (X.sy₁ c).bot (X.R c*X.iy c) else X.sy₁ c
def ty := if X.bounded c then X.ty₀.bot ((X.R c).square*X.iy c) else X.ty₀
def r₀ := X.iy c*(X.mixed*X.V c+X.quad c*(X.V c).square)
def r₁ := X.MC c+rational 520*X.sy c*(X.mixed+point 2*X.quad c*X.V c)
def r₂ := X.quad c*(rational 520).square*X.ty c
def cost := X.r₀ c+(X.r₁ c).square/(point 4*(rational c.d-X.r₂ c))
def w := X.p*X.p*X.z
def left := Coefficients.polynomialPart (rational c.a) (rational c.b) (rational c.c) X.p X.w 1 +
  X.G c*Coefficients.polynomialPart (rational c.e) (rational c.f) (rational c.g) X.p X.w 2
def q := X.ρ*(rational c.i+rational c.j*X.G c)
def poly := X.left c-X.q c*X.p*(X.r c+X.y)+rational c.j*X.H c*X.y*X.r c
def err := (X.u-rational 1 3).square*(rational 4 3-X.u)
def pos := rational 2300*rational 46766 100000*(rational 1814).square*X.p*X.t c*X.err
def extra := X.q c*X.y.square*X.r c
def margin := (X.poly c).lo-(X.cost c).hi + Coefficients.positiveFraction (X.pos c) X.D +
  Coefficients.positiveFraction (X.extra c) (X.p*X.u)

theorem stages : c.accept X =
    if (X.r' c).hi < 0 ∨ X.ρ'.hi < 0 then true else
    if (X.t c).hi ≤ 0 then false else
    if (rational c.d).lo ≤ (X.r₂ c).hi ∨ (X.Y c).lo ≤ 0 then false else
    decide (0 ≤ X.margin c) := by rfl

end HeunSpectralTrees.Finite.High.Box
