module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

/-! # Reducing products of nonnegative intervals

For ordered nonnegative intervals the two extremal products suffice. Computing
those two products and rounding in ℕ gives the same result as evaluating all
four products in ℤ. The fallback covers all other endpoint configurations.
-/

namespace HeunSpectralTrees.Finite.High

namespace Speed

open HeunSpectralTrees.Finite.High.Interval

def fastMul (a b : Interval) : Interval :=
  match a.lo, a.hi, b.lo, b.hi with
  | .ofNat m, .ofNat n, .ofNat u, .ofNat v =>
    cond (Nat.ble m n && Nat.ble u v)
      ⟨Int.ofNat (Nat.div (Nat.mul m u) 1000000000),
       Int.ofNat (Nat.div (Nat.add (Nat.mul n v) 999999999) 1000000000)⟩
      (Interval.mul a b)
  | _, _, _, _ => Interval.mul a b

theorem fastMul_eq : fastMul = Interval.mul := by
  funext a b
  obtain ⟨m,n⟩ := a
  obtain ⟨u,v⟩ := b
  cases m <;> cases n <;> cases u <;> cases v <;> try rfl
  rename_i m n u v
  simp only [fastMul]
  cases e : Nat.ble m n && Nat.ble u v
  · rfl
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at e
  have h₁ : (m:ℤ)*u ≤ m*v := by exact_mod_cast Nat.mul_le_mul_left m e.2
  have h₂ : (m:ℤ)*u ≤ n*u := by exact_mod_cast Nat.mul_le_mul_right u e.1
  have h₃ : (m:ℤ)*v ≤ n*v := by exact_mod_cast Nat.mul_le_mul_right v e.1
  have h₄ : (n:ℤ)*u ≤ n*v := by exact_mod_cast Nat.mul_le_mul_left n e.2
  simp only [Interval.mul,Int.ofNat_eq_natCast, min_eq_left h₁,
    min_eq_left h₄,min_eq_left h₂,max_eq_right h₁,max_eq_right h₄,max_eq_right h₃,
    Bool.cond_true,ceilDiv,scale]
  change (⟨(↑((m*u)/1000000000):ℤ),↑((n*v+999999999)/1000000000)⟩ : Interval) = _
  congr 1
  push_cast
  omega

def speedPoly (prod : Interval → Interval → Interval) (a b c p w : Interval) (n : ℤ) : Interval :=
  letI : Mul Interval := ⟨prod⟩
  let m : Interval := ⟨p.mid,p.mid⟩
  point n * (a+m*(b+c*m)+(p-m)*(b+c*(p+m))) + w*(b+point 2*c*p)

end Speed

end HeunSpectralTrees.Finite.High
