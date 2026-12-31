module

public import HeunSpectralTrees.Setup.Operator
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Counting measures with algebraic multiplicity -/
@[expose] public noncomputable section
namespace HeunSpectralTrees

open MeasureTheory
open scoped ENNReal

def pointMasses (s : Multiset ℂ) : Measure ℂ :=
  (s.map Measure.dirac).sum

theorem pointMasses_cons (z : ℂ) (s : Multiset ℂ) :
    pointMasses (z ::ₘ s) = Measure.dirac z + pointMasses s := by
  simp [pointMasses]

theorem pointMasses_univ (s : Multiset ℂ) :
    pointMasses s Set.univ = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [pointMasses]
  | cons z s ih => simp [pointMasses_cons, ih, add_comm]

theorem pointMasses_singleton (s : Multiset ℂ) (z : ℂ) :
    pointMasses s {z} = s.count z := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [pointMasses]
  | cons w s ih =>
    by_cases h : w = z
    · subst w
      simp [pointMasses_cons, ih, add_comm]
    · simp [pointMasses_cons, ih, h, Ne.symm h]

theorem integrable_pointMasses (s : Multiset ℂ) (f : ℂ → ℂ) :
    Integrable f (pointMasses s) := by
  induction s using Multiset.induction_on with
  | empty => simp [pointMasses]
  | cons z s ih =>
    rw [pointMasses_cons]
    exact (integrable_dirac (by simp)).add_measure ih

theorem integral_pointMasses (s : Multiset ℂ) (f : ℂ → ℂ) :
    ∫ z, f z ∂pointMasses s = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [pointMasses]
  | cons z s ih =>
    rw [pointMasses_cons, integral_add_measure (integrable_dirac (by simp))
      (integrable_pointMasses s f), integral_dirac, ih, Multiset.map_cons, Multiset.sum_cons]

namespace Operator

variable {k : ℕ} (A : Operator k)

def spectralRoots (n : ℕ) : Multiset ℂ :=
  (A.matrix n).charpoly.roots

theorem spectralRoots_card (n : ℕ) : (A.spectralRoots n).card = n + 1 := by
  rw [spectralRoots, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

def spectralMeasure (n : ℕ) : ProbabilityMeasure ℂ :=
  ⟨((n : ℝ≥0∞) + 1)⁻¹ • pointMasses (A.spectralRoots n), by
    rw [isProbabilityMeasure_iff, Measure.smul_apply, pointMasses_univ, spectralRoots_card,
      Nat.cast_add, Nat.cast_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) (by finiteness)⟩

theorem spectralMeasure_singleton (n : ℕ) (z : ℂ) :
    (A.spectralMeasure n : Measure ℂ) {z} =
      ((n : ℝ≥0∞) + 1)⁻¹ * (A.spectralRoots n).count z := by
  change (((n : ℝ≥0∞) + 1)⁻¹ • pointMasses (A.spectralRoots n)) {z} = _
  rw [Measure.smul_apply, pointMasses_singleton, smul_eq_mul]

theorem integral_spectralMeasure (n : ℕ) (f : ℂ → ℂ) :
    (∫ z, f z ∂(A.spectralMeasure n : Measure ℂ)) =
      ((A.spectralRoots n).map f).sum / ((n : ℂ) + 1) := by
  change (∫ z, f z ∂(((n : ℝ≥0∞) + 1)⁻¹ • pointMasses (A.spectralRoots n))) = _
  rw [integral_smul_measure, integral_pointMasses, ENNReal.toReal_inv,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp [Complex.real_smul, div_eq_mul_inv, mul_comm]

end Operator
end HeunSpectralTrees
