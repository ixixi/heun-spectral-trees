module

public import Mathlib.Data.Int.Basic

@[expose] public section

/-! # Integer enclosures at scale 10⁹ and the closed-box subdivision rule

The arithmetic uses mathematical integers with Euclidean division.
No assumption about machine integer overflow is needed.
-/

namespace HeunSpectralTrees.Finite.High

def scale : ℤ := 1000000000

structure Interval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

namespace Interval

def point (n : ℤ) : Interval := ⟨n*scale,n*scale⟩
def ceilDiv (x y : ℤ) := -((-x)/y)
def rational (x : ℤ) (y : ℤ := 1000) : Interval :=
  ⟨x*scale/y,ceilDiv (x*scale) y⟩

def add (a b : Interval) : Interval := ⟨a.lo + b.lo,a.hi + b.hi⟩

def sub (a b : Interval) : Interval := ⟨a.lo - b.hi,a.hi - b.lo⟩

def mul (a b : Interval) : Interval :=
  let x := a.lo*b.lo
  let y := a.lo*b.hi
  let z := a.hi*b.lo
  let w := a.hi*b.hi
  ⟨min (min x y) (min z w) / scale, ceilDiv (max (max x y) (max z w)) scale⟩

def quot (a b : Interval) : Interval :=
  ⟨a.lo*scale/b.hi, ceilDiv (a.hi*scale) b.lo⟩

instance : Add Interval := ⟨add⟩
instance : Sub Interval := ⟨sub⟩
instance : Mul Interval := ⟨mul⟩
instance : Div Interval := ⟨quot⟩

def square (a : Interval) : Interval :=
  let v := a*a
  if 0 ≤ a.lo ∨ a.hi ≤ 0 then v else ⟨0, v.hi⟩

def top (a b : Interval) : Interval := ⟨max a.lo b.lo,max a.hi b.hi⟩
def bot (a b : Interval) : Interval := ⟨min a.lo b.lo,min a.hi b.hi⟩
def meet (a b : Interval) : Interval := ⟨max a.lo b.lo,min a.hi b.hi⟩
def unit (a : Interval) : Interval := meet a ⟨0,scale⟩

def mid (a : Interval) : ℤ := (a.lo+a.hi)/2
def width (a : Interval) : ℤ := a.hi - a.lo
def lower (a : Interval) : Interval := ⟨a.lo,mid a⟩
def upper (a : Interval) : Interval := ⟨mid a,a.hi⟩

end Interval

structure Box where
  p : Interval
  z : Interval
  D : Interval
  v : Interval
  deriving DecidableEq, Repr

namespace Box

def direction (a : Box) : Fin 4 :=
  let x := 6*a.p.width
  let y := 5*a.z.width
  let z := 2*a.D.width
  let w := 3*a.v.width
  if max y (max z w) ≤ x then 0 else if max z w ≤ y then 1
  else if w ≤ z then 2 else 3

def modify (a : Box) (i : Fin 4) (f : Interval → Interval) : Box :=
  match i with
  | 0 => {a with p := f a.p}
  | 1 => {a with z := f a.z}
  | 2 => {a with D := f a.D}
  | 3 => {a with v := f a.v}

def check (accept : Box → Bool) : ℕ → Box → Bool
  | 0, a => accept a
  | n+1, a =>
    accept a || (check accept n (modify a a.direction Interval.upper) &&
      check accept n (modify a a.direction Interval.lower))

end Box

end HeunSpectralTrees.Finite.High
