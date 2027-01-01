module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # A finite primitive for the endpoint-shift loss

The sixteen integrated geometric terms and a quadratic bound for
the remainder cost less than 0.645. This avoids an improper series
interchange at either endpoint.
-/

namespace HeunSpectralTrees.Spatial

open Set Real

noncomputable section

variable {a : ℝ}

theorem log_remainder (ha : 0 < a) (ha' : a ≤ 1) :
    a*(-log a) ≤ (1-a)*(1+a)/2 := by
  let f : ℝ → ℝ := fun x => (1-x^2)/2+x*log x
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (1-x+log x) x := by
    convert ((((hasDerivAt_id' x).pow 2).const_sub 1).div_const 2).add
      ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')) using 1
    field_simp
    ring
  have hm : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => 1-x+log x) (convex_Ioi 0)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have h : 0 < x := interior_subset hx
      linarith [Real.log_le_sub_one_of_pos h]
  have h := hm ha (by norm_num : (1:ℝ) ∈ Ioi 0) ha'
  unfold f at h
  rw [Real.log_one] at h
  linarith

def logTerm (n : ℕ) (x : ℝ) :=
  x^(n+2)*(1/((n:ℝ)+2)^2-log x/((n:ℝ)+2))

def logSum : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => logSum n x + logTerm n x

def logBase (n : ℕ) (x : ℝ) := x*(-log x)*(1-x^n)/(1-x)

def lossPrim (x : ℝ) := logSum 16 x + x^17/34 + x^18/36

def lossSlope (x : ℝ) := logBase 16 x + x^16*(1+x)/2

theorem logTerm_deriv (n : ℕ) (ha : 0 < a) :
    HasDerivAt (logTerm n) (a^(n+1)*(-log a)) a := by
  have h₁ := (hasDerivAt_id' a).pow (n+2)
  have h₂ := ((Real.hasDerivAt_log ha.ne').div_const ((n:ℝ)+2)).const_sub (1/((n:ℝ)+2)^2)
  convert h₁.mul h₂ using 1 <;> try rfl
  simp only [show n+2-1 = n+1 by omega, Nat.cast_add, Nat.cast_ofNat, Pi.pow_apply]
  rw [show n+2 = n+1+1 by omega, pow_succ _ (n+1)]
  field_simp
  ring

theorem logSum_deriv (n : ℕ) (ha : 0 < a) (ha' : a < 1) :
    HasDerivAt (logSum n) (logBase n a) a := by
  induction n with
  | zero => simpa [logSum,logBase] using hasDerivAt_const a (0:ℝ)
  | succ n ih =>
    convert ih.add (logTerm_deriv n ha) using 1 <;> try rfl
    unfold logBase
    have := sub_pos.mpr ha'
    rw [pow_succ]
    field_simp
    ring

theorem lossPrim_deriv (ha : 0 < a) (ha' : a < 1) :
    HasDerivAt lossPrim (lossSlope a) a := by
  convert ((logSum_deriv 16 ha ha').add (((hasDerivAt_id' a).pow 17).div_const 34)).add
    (((hasDerivAt_id' a).pow 18).div_const 36) using 1 <;> try rfl
  unfold lossSlope
  ring

theorem lossSlope_lower (ha : 0 < a) (ha' : a < 1) :
    a*(-log a)/(1-a) ≤ lossSlope a := by
  have h := mul_le_mul_of_nonneg_left (log_remainder ha ha'.le) (pow_nonneg ha.le 15)
  have := sub_pos.mpr ha'
  unfold lossSlope logBase
  field_simp
  linarith

theorem logTerm_bounds (n : ℕ) (ha : 0 < a) (ha' : a ≤ 1) :
    0 ≤ logTerm n a ∧ logTerm n a ≤ logTerm n 1 := by
  unfold logTerm
  constructor
  · refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    exact (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos ha.le ha') (by positivity)).trans
      (by positivity)
  · have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr (pow_pos ha (n+2)))
    rw [Real.log_inv, Real.log_pow, Nat.cast_add,Nat.cast_ofNat] at ht
    rw [one_pow, Real.log_one]
    field_simp at ht ⊢
    linarith

theorem logSum_bounds (n : ℕ) (ha : 0 < a) (ha' : a ≤ 1) :
    0 ≤ logSum n a ∧ logSum n a ≤ logSum n 1 := by
  induction n with
  | zero => simp [logSum]
  | succ n ih =>
    obtain ⟨h,h'⟩ := logTerm_bounds n ha ha'
    exact ⟨add_nonneg ih.1 h, add_le_add ih.2 h'⟩

theorem lossPrim_bounds (ha : 0 < a) (ha' : a ≤ 1) :
    0 ≤ lossPrim a ∧ lossPrim a ≤ 645/1000 := by
  have h := logSum_bounds 16 ha ha'
  have ht : lossPrim 1 ≤ 645/1000 := by norm_num [lossPrim,logSum,logTerm]
  unfold lossPrim at *
  refine ⟨by have := h.1; positivity,le_trans ?_ ht⟩
  exact add_le_add (add_le_add h.2 (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ ha.le ha' _) (by norm_num)))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha.le ha' _) (by norm_num))

end
end HeunSpectralTrees.Spatial
