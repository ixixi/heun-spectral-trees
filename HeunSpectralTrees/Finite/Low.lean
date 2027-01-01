module

public import Mathlib.Data.List.Permutation

@[expose] public section

/-!
# The two-ray calculation in orders three and four

The radius orders list angular labels, numbered from zero on each ray.
The column index is zero-based, so column j represents weight w_(j+1).
A term (h,t) denotes s_h exp(i t π/k). The sign computation uses pairs
(a,b) for a + b √2. This file only uses integers and finite lists.
-/

namespace HeunSpectralTrees.Finite.Low

structure Order where
  m : ℕ
  plus : List ℕ
  minus : List ℕ
  deriving DecidableEq, Repr

def Order.Legal (k : ℕ) (o : Order) : Prop :=
  1 ≤ o.m ∧ o.m ≤ k ∧ o.plus.Perm (List.range o.m) ∧
  o.minus.Perm (List.range (k+1-o.m))

def orders (k : ℕ) : List Order :=
  (List.range' 1 k).flatMap fun m =>
    (List.range m).permutations'.flatMap fun p =>
      (List.range (k+1-m)).permutations'.map fun q => ⟨m,p,q⟩

theorem mem_orders {k : ℕ} {o : Order} : o ∈ orders k ↔ o.Legal k := by
  obtain ⟨m,p,q⟩ := o
  simp only [orders, List.mem_flatMap, List.mem_map, List.mem_permutations',
    Order.mk.injEq, Order.Legal, List.mem_range']
  constructor
  · rintro ⟨m', ⟨i,hi,hi'⟩, p', hp, q', hq, rfl, rfl, rfl⟩
    exact ⟨by omega, by omega, hp, hq⟩
  · rintro ⟨h1,h2,hp,hq⟩
    exact ⟨m, ⟨m-1, by omega, by omega⟩, p,hp,q,hq,rfl,rfl,rfl⟩

inductive Move
  | radial
  | forward (atIdx : ℕ)
  | inverse (atIdx : ℕ)
  deriving DecidableEq, Repr

def moves (k : ℕ) : List Move :=
  .radial :: if k = 4 then (List.range (k+1)).flatMap fun i =>
    [.forward i, .inverse i] else []

def Move.Legal (k : ℕ) : Move → Prop
  | .radial => True
  | .forward i | .inverse i => k = 4 ∧ i < k+1

theorem mem_moves {k : ℕ} {op : Move} : op ∈ moves k ↔ op.Legal k := by
  by_cases h : k = 4 <;> cases op <;> simp [moves, h, Move.Legal]

abbrev Term := ℕ × ℤ
abbrev Column := List Term
abbrev Row := ℕ → Column

/-- Stop at the target. A crossing changes the phase by one unit in
the direction determined by the angular order, not the radius order. -/
def collect (k target j : ℕ) (negative : Bool) : List ℕ → ℕ → ℤ → Column
  | [], _, _ => []
  | z :: zs, r, t =>
    let idx := if negative then k+1-r else r
    let rest := if z = target then [] else
      collect k target j negative zs (r+1) (if z < target then t+1 else t-1)
    if idx = 0 then (j,t) :: rest
    else if idx = k+1 then (j+1,t) :: rest
    else if idx = j+1 then (1,t) :: rest
    else rest

def radial (k : ℕ) (o : Order) (i : ℕ) : Row := fun j =>
  if i < o.m then collect k i j false o.plus 0 (-(2*i : ℤ))
  else collect k (i-o.m) j true o.minus 0 (1-2*(i : ℤ))

def shift (v : Row) (t : ℤ) : Row := fun j => (v j).map fun x => (x.1, x.2+t)

def adjacent (k i : ℕ) : ℕ := (i+1) % (k+1)

/-- T⁺ and T⁻ in (7.3). A phase increment k implements negation. -/
def act (k : ℕ) (v : ℕ → Row) (op : Move) (i : ℕ) : Row :=
  match op with
  | .radial => v i
  | .forward h =>
    let l := adjacent k h
    if i = h then shift (v l) 2
    else if i = l then fun j => v h j ++ v l j ++ shift (v l) (k+2 : ℤ) j
    else v i
  | .inverse h =>
    let l := adjacent k h
    if i = h then fun j => v h j ++ v l j ++ shift (v h) ((k : ℤ)-2) j
    else if i = l then shift (v h) (-2)
    else v i

abbrev RootPair := ℤ × ℤ

def add (x y : RootPair) : RootPair := (x.1+y.1,x.2+y.2)
def mul (x y : RootPair) : RootPair :=
  (x.1*y.1 + 2*x.2*y.2, x.1*y.2+x.2*y.1)

def sine (k : ℕ) (j : ℤ) : RootPair :=
  let n := (j % (2*(k : ℤ))).toNat
  if k = 3 then
    match n with
    | 1 | 2 => (1,0)
    | 4 | 5 => (-1,0)
    | _ => (0,0)
  else
    match n with
    | 1 | 3 => (1,0)
    | 2 => (0,1)
    | 5 | 7 => (-1,0)
    | 6 => (0,-1)
    | _ => (0,0)

def atom (k : ℕ) (x y : Term) : RootPair :=
  mul (mul (sine k x.1) (sine k y.1)) (sine k (x.2-y.2))

def cross (k : ℕ) (v w : Column) : RootPair :=
  v.foldr (fun x s => w.foldr (fun y t => add (atom k x y) t) s) (0,0)

def H (k : ℕ) (v w : Row) (j l : ℕ) : RootPair :=
  add (cross k (v j) (w l)) (cross k (v l) (w j))

def sign (x : RootPair) : Ordering :=
  let (a,b) := x
  let c := if 0 ≤ a*b then a+b else a*(a*a-2*b*b)
  if c < 0 then .lt else if c = 0 then .eq else .gt

def signs (k : ℕ) (v w : Row) : List Ordering :=
  (List.range k).flatMap fun j => (List.range k).map fun l => sign (H k v w j l)

def forms (k : ℕ) (o : Order) : List (List Ordering) :=
  (moves k).flatMap fun op =>
    let v := act k (radial k o) op
    (List.range (k+1)).map fun i => signs k (v i) (v (adjacent k i))

structure Report where
  count : ℕ
  positive : ℕ
  zero : ℕ
  negative : ℕ
  strict : Bool
  deriving Repr, DecidableEq

def sumReports (r s : Report) : Report :=
  ⟨r.count+s.count, r.positive+s.positive, r.zero+s.zero,
   r.negative+s.negative, r.strict && s.strict⟩

def report (s : List Ordering) : Report :=
  ⟨1, s.count .gt, s.count .eq, s.count .lt, s.contains .gt && !(s.contains .lt)⟩

def empty : Report := ⟨0, 0, 0, 0, true⟩

def checkForms (l : List (List Ordering)) : Report :=
  l.foldr (fun x r => sumReports (report x) r) empty

def audit (k : ℕ) (os : List Order) : Report :=
  os.foldr (fun o r => sumReports (checkForms (forms k o)) r) empty

end HeunSpectralTrees.Finite.Low
