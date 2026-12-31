module

public import HeunSpectralTrees.Setup.Operator
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # The finite-dimensional spectral problem -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator
open Polynomial Module.End

variable {k : ℕ} (A : Operator k)

def polynomialMap (n : ℕ) : Module.End ℂ ℂ[X] :=
  LinearMap.mulLeft ℂ X - (A.lambda n)⁻¹ •
    ∑ j ∈ Finset.Icc 1 k, (LinearMap.mulLeft ℂ (A.Q j)).comp
      ((derivative : Module.End ℂ ℂ[X]) ^ j)

theorem polynomialMap_apply (n : ℕ) (p : ℂ[X]) :
    A.polynomialMap n p = A.action n p := by
  simp [polynomialMap, LinearMap.sum_apply, Module.End.pow_apply, action, differential]

theorem mem_space {p : ℂ[X]} {n : ℕ} :
    p ∈ degreeLT ℂ (n+1) ↔ p.natDegree ≤ n := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero, natDegree_le_iff_coeff_eq_zero]
  exact Iff.rfl

def restriction {n : ℕ} (hn : A.lambda n ≠ 0) : Module.End ℂ (degreeLT ℂ (n+1)) :=
  ((A.polynomialMap n).comp (degreeLT ℂ (n+1)).subtype).codRestrict _ (by
    intro p
    rw [LinearMap.comp_apply, Submodule.subtype_apply, polynomialMap_apply, mem_space]
    exact A.action_natDegree_le hn (mem_space.mp p.property))

theorem restriction_apply {n : ℕ} (hn : A.lambda n ≠ 0) (p : degreeLT ℂ (n+1)) :
    ↑(A.restriction hn p) = A.action n p := A.polynomialMap_apply _ _

theorem matrix_eq_toMatrix {n : ℕ} (hn : A.lambda n ≠ 0) :
    A.matrix n = LinearMap.toMatrix (degreeLT.basis ℂ (n+1))
      (degreeLT.basis ℂ (n+1)) (A.restriction hn) := by
  ext i j
  rw [LinearMap.toMatrix_apply, degreeLT.basis_repr, restriction_apply, degreeLT.basis_val]
  rfl

theorem charpoly_root_iff {n : ℕ} (hn : A.lambda n ≠ 0) (t : ℂ) :
    (A.matrix n).charpoly.IsRoot t ↔ ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧
      A.differential p = A.lambda n • ((X - C t) * p) := by
  rw [A.matrix_eq_toMatrix hn, LinearMap.charpoly_toMatrix,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro ht
    obtain ⟨p,hp⟩ := ht.exists_hasEigenvector
    refine ⟨p, fun hz => hp.2 (Subtype.ext hz), mem_space.mp p.property, ?_⟩
    rw [← A.action_eq_iff hn, ← A.restriction_apply hn, hp.apply_eq_smul]
    rfl
  · rintro ⟨p,hp,hdeg,h⟩
    let s : degreeLT ℂ (n+1) := ⟨p, mem_space.mpr hdeg⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := s)
    rw [hasEigenvector_iff, mem_eigenspace_iff]
    constructor
    · apply Subtype.ext
      rw [A.restriction_apply]
      exact (A.action_eq_iff hn p t).mpr h
    · intro hs
      exact hp (congrArg (fun q : degreeLT ℂ (n+1) => q.val) hs)

theorem eigen_lambda {n : ℕ} {p : ℂ[X]} {t : ℂ} (hp : p ≠ 0)
    (h : A.differential p = A.lambda n • ((X - C t) * p)) :
    A.lambda p.natDegree = A.lambda n := by
  have eq := A.differential_coeff_succ (p := p) le_rfl
  rw [h, coeff_smul, smul_eq_mul, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self p.natDegree), mul_zero, sub_zero,
    coeff_natDegree] at eq
  exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hp) eq.symm

end HeunSpectralTrees.Operator
