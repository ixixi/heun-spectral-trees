module

public import HeunSpectralTrees.Finite.Boxes

@[expose] public section

/-! # Closed-box test for the four scalar variables

The six rows are in units of 1/1000. A zero upper order denotes an
unbounded range. The bound `cap` is only used as a lower bound if
`bounded` is false. A vanished denominator contributes zero in the
two nonnegative terms of the lower estimate.
-/

namespace HeunSpectralTrees.Finite.High

structure Coefficients where
  first : ℕ
  last : ℕ
  d : ℤ
  U : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  i : ℤ
  j : ℤ
  deriving Repr

def constants : Fin 6 → Coefficients
  | 0 => ⟨5,5,1650,837,-190,2600,-797,1110,-1480,653,109,1064⟩
  | 1 => ⟨6,7,1700,896,2200,-1463,1044,-1263,2561,-1091,0,0⟩
  | 2 => ⟨8,10,1750,950,990,1151,-189,1017,-1763,954,0,0⟩
  | 3 => ⟨11,15,1750,1050,1030,2302,-1082,843,-2396,1740,0,0⟩
  | 4 => ⟨16,31,1750,1050,1060,2149,-1067,228,-1355,1355,0,0⟩
  | 5 => ⟨32,0,1750,1050,1320,1995,-985,548,-1986,1690,0,0⟩

namespace Coefficients

open Interval

def pRange (c : Coefficients) : Interval :=
  ⟨if c.last = 0 then scale else (rational (c.last+1) c.last).lo,
    (rational (c.first+1) c.first).hi⟩

def invN (c : Coefficients) : Interval :=
  ⟨if c.last = 0 then 0 else (rational 1 (c.last+1)).lo,
    (rational 1 (c.first+1)).hi⟩

def initial (c : Coefficients) : Box :=
  ⟨⟨0,c.pRange.hi⟩,⟨0,scale⟩,⟨0,scale⟩,⟨0,scale⟩⟩

def polynomialPart (a b c p w : Interval) (n : ℤ) : Interval :=
  let m : Interval := ⟨p.mid,p.mid⟩
  point n * (a+m*(b+c*m)+(p-m)*(b+c*(p+m))) + w*(b+point 2*c*p)

def positiveFraction (a b : Interval) : ℤ :=
  if 0 < b.hi then a.lo * scale / b.hi else 0

def accept (c : Coefficients) (X : Box) : Bool :=
  let p := X.p
  let z := X.z
  let D := X.D
  let v := X.v
  let B := rational 2300
  let J := rational 520
  let d := rational c.d
  let iN := c.invN
  let P := c.pRange
  let y := point 1 - p
  let r' := P - p
  let ρ' := point 1 - p*(point 1-z)
  if r'.hi < 0 ∨ ρ'.hi < 0 then true else
    let r : Interval := ⟨max 0 r'.lo, r'.hi⟩
    let ρ := ρ'.unit
    let t₁ := point 1 - p*(point 1 - iN - z)
    let t₂ := ρ + p*iN
    let t : Interval := ⟨max (max t₁.lo iN.lo) t₂.lo,min t₁.hi t₂.hi⟩
    if t.hi ≤ 0 then false else
      let Xp := D*p
      let cap := 100 * scale
      let rl := min cap (Xp.lo * scale / t.hi)
      let bounded := decide (0 < t.lo ∧ Xp.hi*scale ≤ t.lo*cap)
      let rh := if bounded then ceilDiv (Xp.hi*scale) t.lo else cap
      let R : Interval := ⟨rl,rh⟩
      let w := p*p*z
      let G' := R*z
      let G : Interval := ⟨max 0 G'.lo,if bounded then min G'.hi D.hi else D.hi⟩
      let H := if 0 < t.lo ∧ 0 < c.j then (D*ρ/t).unit else ⟨0,scale⟩
      let u := z*v
      let F := G*v
      let b := p*(point 1-u)
      let W := rational 1526*p*D
      let g := point 1-rational 500*ρ
      let Y := B+J*R.square*g+d*G*(point 2-rational 1500*v)
      let C := rational 1814
      let pi := rational 3141593 1000000
      let U := if p.hi ≤ 1050*scale/1000 ∧ c.U = 837 then rational 823 else rational c.U
      let V₀ := rational 1450
      let V := if 0 < p.lo then V₀.bot ((point 1).top (point 2*pi*(P-point 1)/p)) else V₀
      let L := pi*b*U
      let M := C*(point 1-u)*t
      let MC := top (L+rational 785*M) (rational 2 3*L+rational 1092*M)
      let mixed := C*b*W/point 2
      let quad := (C*b).square*F/point 4
      let iy : Interval := ⟨0,ceilDiv (scale*scale) Y.lo⟩
      let sy₀ : Interval := ⟨0,(rational 647).hi⟩
      let ty₀ : Interval := ⟨0,(point 1/(J*g)).hi⟩
      let sy₁ := if scale < rl then sy₀.bot (point 1/(J*g*R)) else sy₀
      let sy := if bounded then sy₁.bot (R*iy) else sy₁
      let ty := if bounded then ty₀.bot (R.square*iy) else ty₀
      let r₀ := iy*(mixed*V+quad*V.square)
      let r₁ := MC+J*sy*(mixed+point 2*quad*V)
      let r₂ := quad*J.square*ty
      if d.lo ≤ r₂.hi ∨ Y.lo ≤ 0 then false else
        let cost := r₀ + r₁.square / (point 4*(d-r₂))
        let left := polynomialPart (rational c.a) (rational c.b) (rational c.c) p w 1 +
          G*polynomialPart (rational c.e) (rational c.f) (rational c.g) p w 2
        let q := ρ*(rational c.i+rational c.j*G)
        let poly := left-q*p*(r+y)+rational c.j*H*y*r
        let err := (u-rational 1 3).square*(rational 4 3-u)
        let pos := B*rational 46766 100000*C.square*p*t*err
        let extra := q*y.square*r
        decide (0 ≤ poly.lo-cost.hi + positiveFraction pos D + positiveFraction extra (p*u))

end Coefficients

end HeunSpectralTrees.Finite.High
