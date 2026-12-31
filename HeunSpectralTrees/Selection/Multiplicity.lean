module

public import HeunSpectralTrees.Selection.Ratios
public import HeunSpectralTrees.Setup.Operator
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Multiplicity at ordinary points of the leading coefficient

Leibniz's rule gives the required local uniqueness directly for polynomial
eigenfunctions, without importing a uniqueness theorem for analytic ODEs.
-/

@[expose] public noncomputable section

open Polynomial

namespace HeunSpectralTrees.Selection

variable {S : ℂ[X]} {z : ℂ}

theorem jet_add (S : ℂ[X]) (r j : ℕ) :
    jet (jet S j) r = jet S (r+j) := (Function.iterate_add_apply derivative r j S).symm

theorem eval_jet_lt_multiplicity {j : ℕ} (hj : j < S.rootMultiplicity z) :
    (jet S j).eval z = 0 :=
  isRoot_iterate_derivative_of_lt_rootMultiplicity hj

theorem eval_jet_multiplicity_ne_zero (hs : S ≠ 0) (z : ℂ) :
    (jet S (S.rootMultiplicity z)).eval z ≠ 0 := by
  intro h
  apply (lt_irrefl (S.rootMultiplicity z))
  apply lt_rootMultiplicity_of_isRoot_iterate_derivative hs
  intro i hi
  rcases hi.eq_or_lt with hi | hi
  · exact hi.symm ▸ h
  · exact eval_jet_lt_multiplicity hi

/-- The only possibly nonzero Leibniz summand has all derivatives
on the second factor. -/
theorem eval_jet_mul_jet (P : ℂ[X]) {r j : ℕ} (h : r+j ≤ S.rootMultiplicity z) :
    (jet (P * jet S j) r).eval z = P.eval z * (jet S (r+j)).eval z := by
  change (derivative^[r] (P * jet S j)).eval z = _
  rw [iterate_derivative_mul, eval_finsetSum,
    Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (Nat.lt_succ_self r))]
  · rw [Nat.choose_self, one_smul, Nat.sub_self, Function.iterate_zero_apply, eval_mul]
    exact congrArg (P.eval z * ·) (congrArg (eval z) (jet_add S r j))
  · intro i hi hir
    have hi' := Finset.mem_range.mp hi
    have hv : (derivative^[i] (jet S j)).eval z = 0 := by
      change (jet (jet S j) i).eval z = 0
      rw [jet_add, eval_jet_lt_multiplicity (by omega : i+j < S.rootMultiplicity z)]
    rw [eval_smul, eval_mul, hv, mul_zero, smul_zero]

theorem multiplicity_lt_order {k : ℕ} {A : Operator k} {b t : ℂ} (hs : S ≠ 0)
    (he : A.differential S = b • ((X - C t) * S)) (hq : (A.Q k).eval z ≠ 0) :
    S.rootMultiplicity z < k := by
  by_contra! h
  let r := S.rootMultiplicity z - k
  have heq : r + k = S.rootMultiplicity z := Nat.sub_add_cancel h
  have hlt : r < S.rootMultiplicity z := by have := A.pos; omega
  have hzero : (jet ((X - C t) * S) r).eval z = 0 := by
    have ht := eval_jet_mul_jet (X - C t) (show r+0 ≤ S.rootMultiplicity z by omega)
    simpa [eval_jet_lt_multiplicity hlt] using ht
  have hsum : ∑ j ∈ Finset.Icc 1 k, (jet (A.Q j * jet S j) r).eval z = 0 := by
    have hh := congrArg (fun P ↦ (jet P r).eval z) he
    simp only [Operator.differential, jet, iterate_derivative_sum, eval_finsetSum,
      iterate_derivative_smul, eval_smul] at hh
    exact hh.trans (congrArg (b • ·) hzero |>.trans (smul_zero _))
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_Icc.mpr ⟨A.pos, le_rfl⟩)] at hsum
  · rw [eval_jet_mul_jet _ heq.le, heq] at hsum
    exact mul_ne_zero hq (eval_jet_multiplicity_ne_zero hs z) hsum
  · intro j hj hjk
    have hj' := (Finset.mem_Icc.mp hj).2
    rw [eval_jet_mul_jet _ (by omega : r+j ≤ S.rootMultiplicity z),
        eval_jet_lt_multiplicity (by omega : r+j < S.rootMultiplicity z), mul_zero]

end HeunSpectralTrees.Selection
