module

public import HeunSpectralTrees.Spatial.Curve
public import HeunSpectralTrees.Spatial.Slope

/-! # Integer checks of the piecewise cubic upper bound -/

@[expose] public section

namespace HeunSpectralTrees.Spatial

/-- Common scale, half of the row coefficient, angular bound, and the three
parameters of the envelope. -/
structure Parameters where
  s : ℤ
  e : ℤ
  A : ℤ
  U : ℤ
  g : ℤ
  V : ℤ

/-- Abscissa, tail scale, tent height and value of the cubic. -/
structure Knot where
  x : ℤ
  d : ℤ
  h : ℤ
  a : ℤ

/-- The middle two cubic coefficients include the binomial factor three. -/
structure Piece where
  b : ℤ
  c : ℤ
  next : Knot

def Parameters.ok (p : Parameters) : Bool :=
  decide (0 < p.s ∧ 0 ≤ p.e ∧ 0 < p.U ∧ 0 ≤ p.g ∧ p.g ≤ p.A ∧ 0 ≤ p.V)

def Knot.ok (k : ℕ) (s : ℤ) (t : Knot) : Bool :=
  decide (0 ≤ t.x ∧ t.x ≤ (k+1:ℤ)*s ∧ (k+1:ℤ)*t.d+t.x = (k+1:ℤ)*s ∧
    (t.x ≤ s ∧ t.h = t.x ∨ s ≤ t.x ∧ (k:ℤ)*t.h+t.x = (k+1:ℤ)*s))

def Piece.ok (p : Parameters) (t : Knot) (z : Piece) : Bool :=
  decide (t.x < z.next.x ∧ (z.next.x ≤ p.s ∨ p.s ≤ t.x)) &&
  slopeCheck p.s p.e t.x z.next.x t.h z.next.h t.a z.b z.c z.next.a &&
  curveCheck p.s p.A p.U p.g p.V t.d z.next.d t.a z.b z.c z.next.a

/-- Consecutive pieces share the entire knot. Each cell lies on just one
branch of the tent and the last bound is exactly zero. -/
def checkFrom (k : ℕ) (p : Parameters) (t : Knot) : List Piece → Bool
  | [] => t.ok k p.s && decide (t.x = (k+1:ℤ)*p.s ∧ t.a = 0)
  | z :: zs => t.ok k p.s && z.ok p t && checkFrom k p z.next zs

structure Certificate where
  params : Parameters
  first : Knot
  pieces : List Piece

def Certificate.ok (k : ℕ) (z : Certificate) : Bool :=
  z.params.ok && decide (z.first.x = 0) && checkFrom k z.params z.first z.pieces

end HeunSpectralTrees.Spatial
