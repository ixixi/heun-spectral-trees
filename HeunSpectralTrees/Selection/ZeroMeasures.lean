module

public import HeunSpectralTrees.Selection.Potentials
public import HeunSpectralTrees.Setup.Measure
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Zero-counting probabilities in the eigenpolynomial plane
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology
open scoped ENNReal

namespace HeunSpectralTrees.Selection

/-- The probability of the roots with multiplicity. For degree zero a
Dirac mass makes sequences total; this convention disappears in every
application where the degree tends to infinity. -/
def zeroMeasure (S : ℂ[X]) : ProbabilityMeasure ℂ :=
  ⟨if S.natDegree = 0 then Measure.dirac 0
    else (S.natDegree : ℝ≥0∞)⁻¹ • pointMasses S.roots, by
    split
    · infer_instance
    · rename_i hd
      rw [isProbabilityMeasure_iff, Measure.smul_apply, pointMasses_univ,
          ← (IsAlgClosed.splits S).natDegree_eq_card_roots, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hd) (by finiteness)⟩

theorem zeroMeasure_eq {S : ℂ[X]} (hd : 0 < S.natDegree) :
    (zeroMeasure S : Measure ℂ) = (S.natDegree : ℝ≥0∞)⁻¹ • pointMasses S.roots := by
  change (if S.natDegree = 0 then Measure.dirac (0 : ℂ)
    else (S.natDegree : ℝ≥0∞)⁻¹ • pointMasses S.roots) = _
  rw [ite_eq_right hd.ne']

theorem zeroMeasure_jet_eq {S : ℂ[X]} {j : ℕ} (hj : j < S.natDegree) :
    (zeroMeasure (jet S j) : Measure ℂ) =
      (((S.natDegree - j : ℕ) : ℝ≥0∞))⁻¹ • pointMasses (jet S j).roots := by
  rw [zeroMeasure_eq (show 0 < (jet S j).natDegree by rw [natDegree_jet]; omega),
    natDegree_jet]

/-- The two integral kernels are taken with their a.e. representatives. -/
def cauchy (μ : Measure ℂ) (z : ℂ) : ℂ := ∫ x, 1 / (z-x) ∂μ

def logKernel (μ : Measure ℂ) (z : ℂ) : ℝ := ∫ x, Real.log ‖z-x‖ ∂μ

theorem cauchy_zeroMeasure {S : ℂ[X]} (hd : 0 < S.natDegree) (z : ℂ) :
    cauchy (zeroMeasure S) z = zeroTransform S z := by
  rw [cauchy, zeroMeasure_eq hd, integral_smul_measure, integral_pointMasses, zeroTransform]
  simp [Complex.real_smul, div_eq_mul_inv, mul_comm]

theorem integral_real_pointMasses (s : Multiset ℂ) (f : ℂ → ℝ) :
    ∫ z, f z ∂pointMasses s = (s.map f).sum := by
  have hint (m : Multiset ℂ) : Integrable f (pointMasses m) := by
    induction m using Multiset.induction_on with
    | empty => simp [pointMasses]
    | cons z m ih =>
      rw [pointMasses_cons]
      exact (integrable_dirac (by simp)).add_measure ih
  induction s using Multiset.induction_on with
  | empty => simp [pointMasses]
  | cons z s ih =>
    rw [pointMasses_cons, integral_add_measure (integrable_dirac (by simp))
      (hint s), integral_dirac, ih, Multiset.map_cons, Multiset.sum_cons]

theorem logKernel_zeroMeasure {S : ℂ[X]} (hd : 0 < S.natDegree) (z : ℂ) :
    logKernel (zeroMeasure S) z = zeroLog S z := by
  rw [logKernel, zeroMeasure_eq hd, integral_smul_measure, integral_real_pointMasses, zeroLog]
  simp [div_eq_mul_inv, mul_comm]

theorem ae_eval_ne_zero (μ : Measure ℂ) [NullSingletonClass μ]
    {P : ℂ[X]} (hp : P ≠ 0) : ∀ᵐ z ∂μ, P.eval z ≠ 0 := by
  filter_upwards [P.roots.toFinset.finite_toSet.countable.ae_notMem μ] with z hz
  intro hv
  exact hz (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hv))

/-- A single null set works for all degrees and all derivatives in range. -/
theorem ae_jet_ne_zero (μ : Measure ℂ) [NullSingletonClass μ] (S : ℕ → ℂ[X]) :
    ∀ᵐ z ∂μ, ∀ i j, j < (S i).natDegree → (jet (S i) j).eval z ≠ 0 := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  by_cases hj : j < (S i).natDegree
  · exact (ae_eval_ne_zero μ (jet_ne_zero hj)).mono fun _ hz _ ↦ hz
  · exact Eventually.of_forall fun _ h ↦ (hj h).elim

theorem tendsto_natDegree_jet {S : ℕ → ℂ[X]}
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop) (j : ℕ) :
    Tendsto (fun i ↦ (jet (S i) j).natDegree) atTop atTop := by
  refine tendsto_atTop.2 fun m ↦ ?_
  filter_upwards [hd.eventually (eventually_ge_atTop (m+j))] with i hi
  rw [natDegree_jet]
  omega

end HeunSpectralTrees.Selection
