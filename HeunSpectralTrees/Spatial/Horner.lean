module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! # Exact integer checks of one-variable polynomials on the unit interval

On the j-th cell put x = (j+t)/n with 0 ≤ t ≤ 1. Recursion on the
coefficients forms the polynomial in t multiplied by a positive power
of n. Horner evaluation from below then requires only addition and min.
-/

@[expose] public section

namespace HeunSpectralTrees.Spatial

namespace Poly

noncomputable def val : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::p, x => a+x*val p x

noncomputable def slope : List ℤ → ℝ → ℝ
  | [], _ => 0
  | _::p, x => val p x + x*slope p x

theorem val_deriv (p : List ℤ) (x : ℝ) : HasDerivAt (val p) (slope p x) x := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih =>
    simpa only [slope,one_mul] using! ((hasDerivAt_id' x).mul ih).const_add (a:ℝ)

def offset (a : ℤ) : List ℤ → List ℤ
  | [] => [a]
  | b::p => (a+b)::p

def byLinear (j : ℤ) : List ℤ → List ℤ
  | [] => []
  | a::p => (j*a)::offset a (byLinear j p)

def rebase (j n : ℤ) : List ℤ → List ℤ
  | [] => []
  | a::p => offset (a*n^(p.length+1)) (byLinear j (rebase j n p))

def low : List ℤ → ℤ
  | [] => 0
  | a::p => a+min 0 (low p)

def scan (n : ℕ) (p : List ℤ) : ℕ → Bool
  | 0 => true
  | j+1 => scan n p j && decide (0 ≤ low (rebase j n p))

theorem val_offset (a : ℤ) (p : List ℤ) (x : ℝ) :
    val (offset a p) x = a + val p x := by
  cases p <;> simp [offset,val,add_assoc]

theorem val_byLinear (j : ℤ) (p : List ℤ) (x : ℝ) :
    val (byLinear j p) x = (j+x)*val p x := by
  induction p with
  | nil => simp [byLinear,val]
  | cons a p ih =>
    rw [byLinear,val,val_offset,ih,val,Int.cast_mul]
    ring

theorem val_rebase (j n : ℤ) (p : List ℤ) (x : ℝ) (hn : 0 < (n:ℝ)) :
    val (rebase j n p) x = (n:ℝ)^p.length * val p ((j+x)/n) := by
  induction p with
  | nil => simp [rebase,val]
  | cons a p ih =>
    rw [rebase,val_offset,val_byLinear,ih,val,List.length_cons,Int.cast_mul,Int.cast_pow,pow_succ]
    field_simp

theorem val_low (p : List ℤ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (low p:ℝ) ≤ val p x := by
  induction p with
  | nil => simp [low,val]
  | cons a p ih =>
    rw [low,val,Int.cast_add,Int.cast_min,Int.cast_zero]
    apply add_le_add_right
    rcases le_total 0 (val p x) with h|h
    · exact (min_le_left _ _).trans (mul_nonneg hx h)
    · exact (min_le_right _ _).trans (ih.trans (by nlinarith))

theorem scan_cell {n m : ℕ} {p : List ℤ} (h : scan n p m) :
    ∀ j : ℕ, j < m → 0 ≤ low (rebase j n p) := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    intro j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h'|h'
    · exact ih h.1 j h'
    · subst j; exact h.2

theorem scan_sound {n : ℕ} {p : List ℤ} (hn : 0 < n) (h : scan n p n)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ val p x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 ≤ (n:ℝ)*x := mul_nonneg hn'.le hx
  have ht : (n:ℝ)*x ≤ n := mul_le_of_le_one_right hn'.le hx'
  have hex (m : ℕ) (hm : 0 < m) (hu : (n:ℝ)*x ≤ m) :
      ∃ j : ℕ, j < m ∧ (j:ℝ) ≤ n*x ∧ n*x ≤ (j:ℝ)+1 := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [Nat.cast_succ] at hu
      rcases le_or_gt (m:ℝ) ((n:ℝ)*x) with hv|hv
      · exact ⟨m,by omega,hv,hu⟩
      · have hm' : 0 < m := by exact_mod_cast hs.trans_lt hv
        obtain ⟨j,hj,h₁,h₂⟩ := ih hm' hv.le
        exact ⟨j,by omega,h₁,h₂⟩
  obtain ⟨j,hj,h₁,h₂⟩ := hex n hn ht
  have h₃ := val_low (rebase j n p) (sub_nonneg.mpr h₁) (by linarith : (n:ℝ)*x-j ≤ 1)
  have he := le_trans (show (0:ℝ) ≤ (low (rebase j n p):ℝ) by
    exact_mod_cast scan_cell h j hj) h₃
  rw [val_rebase _ _ _ _ (by exact_mod_cast hn'),
    Int.cast_natCast, Int.cast_natCast, add_sub_cancel, mul_div_cancel_left₀ _ hn'.ne'] at he
  exact nonneg_of_mul_nonneg_right he (by positivity)

end Poly

end HeunSpectralTrees.Spatial
