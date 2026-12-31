module

public import HeunSpectralTrees.Periods.Unicity
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-! # A first-order system for the Picard–Fuchs equation -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Finset Filter
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {F : ℂ → ℂ}

def pfCoeff (k : ℕ) (Q : ℂ[X]) (j : ℕ) (z : ℂ) :=
  ((k:ℂ)+1-j)/((j.factorial:ℂ)*rising (alpha k) (k-j)) *
    (derivative^[j] Q).eval z

def pfCoordinate (x : Fin k → ℂ) (i : ℕ) :=
  if h : i < k then x ⟨i,h⟩ else 0

def pfRest (k : ℕ) (Q : ℂ[X]) (z : ℂ) (x : Fin k → ℂ) :=
  ∑ j ∈ range k, pfCoeff k Q (j+1) z * pfCoordinate x (k-(j+1))

def pfSystem (k : ℕ) (Q : ℂ[X]) (z : ℂ) (x : Fin k → ℂ) (i : Fin k) :=
  if h : i.val+1 < k then x ⟨i.val+1,h⟩
  else (-1/((k:ℂ)-1)-pfRest k Q z x) / pfCoeff k Q 0 z

def pfJet (k : ℕ) (F : ℂ → ℂ) (z : ℂ) (i : Fin k) := iteratedDeriv i.val F z

theorem pf_leading (hk : 2 ≤ k) (ht : Q.eval t ≠ 0) : pfCoeff k Q 0 t ≠ 0 := by
  simp only [pfCoeff,Nat.cast_zero,sub_zero,Nat.factorial_zero,Nat.cast_one,one_mul,
    tsub_zero,Function.iterate_zero_apply]
  exact mul_ne_zero (div_ne_zero (by exact_mod_cast Nat.succ_ne_zero k)
    (rising_alpha_ne_zero hk _)) ht

theorem pf_rest_eq (k : ℕ) (Q : ℂ[X]) (F : ℂ → ℂ) (t : ℂ) :
    pfOperator k Q F t = pfCoeff k Q 0 t * iteratedDeriv k F t + pfRest k Q t (pfJet k F t) := by
  change (∑ j ∈ range (k+1), pfCoeff k Q j t * iteratedDeriv (k-j) F t) = _
  rw [sum_range_succ',Nat.sub_zero,add_comm]
  apply congrArg (pfCoeff k Q 0 t * iteratedDeriv k F t + ·)
  unfold pfRest
  apply sum_congr rfl
  intro i hi
  have : k-(i+1) < k := by have := mem_range.mp hi; omega
  simp only [pfCoordinate,dite_eq_left this,pfJet]

theorem pfJet_deriv (hk : 2 ≤ k) (ht : Q.eval t ≠ 0)
    (ha : AnalyticAt ℂ F t) (he : pfOperator k Q F t = -1/((k:ℂ)-1)) :
    HasDerivAt (pfJet k F) (pfSystem k Q t (pfJet k F t)) t := by
  rw [hasDerivAt_pi]
  intro i
  have h : DifferentiableAt ℂ (iteratedDeriv i.val F) t := by
    rw [iteratedDeriv_eq_iterate]
    exact (ha.iterated_deriv i.val).differentiableAt
  apply h.hasDerivAt.congr_deriv
  rw [← iteratedDeriv_succ,pfSystem]
  split
  · exact rfl
  · have : i.val+1 = k := by omega
    rw [this,eq_div_iff (pf_leading hk ht),mul_comm,eq_sub_iff_add_eq,← pf_rest_eq]
    exact he

end HeunSpectralTrees.Periods
