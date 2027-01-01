module

public import HeunSpectralTrees.LowRadial.Chart
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

/-! # The same radial integrals on ordered boundary configurations -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory Finset
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)}

def term (i : Fin (k+1)) (Q : Fin (k+1) → ℂ) (t : ℝ) (j : Fin (k+1)) :=
  if j = i then density k t else sheet Q i j t

def kernel (i : Fin (k+1)) (Q : Fin (k+1) → ℂ) (t : ℝ) :=
  ∏ j, term i Q t j

def periods (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :=
  radialFactor Q i * ∫ t in Ioo (0:ℝ) 1, kernel i Q t

theorem kernel_sheet (i : Fin (k+1)) (Q : Fin (k+1) → ℂ) (t : ℝ) :
    kernel i Q t = density k t * ∏ j ∈ Finset.univ.erase i, sheet Q i j t := by
  rw [kernel,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [show term i Q t i = density k t by simp [term]]
  congr 1
  exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1

theorem kernel_strict (i : Fin (k+1)) (hQ : Q ∈ tube k) {t : ℝ} (ht : 0 ≤ t) :
    kernel i Q t = density k t * regularPart i (Q,(t:ℂ)) := by
  rw [kernel_sheet]
  congr 1
  exact prod_congr rfl fun j hj => sheet_eq hQ (mem_erase.mp hj).1 ht

theorem periods_strict (hQ : Q ∈ tube k) : periods Q = strictPeriods Q := by
  funext i
  rw [periods,strictPeriods]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  exact fun _ ht => kernel_strict i hQ ht.1.le

theorem smooth_periods (hk : 1 < k) : SmoothPeriods (k := k) periods := by
  intro i
  exact (smooth_strict hk i).congr (fun _ hP => congrFun (periods_strict hP) i)

theorem kernel_measurable (i : Fin (k+1)) (Q : Fin (k+1) → ℂ) :
    Measurable (kernel i Q) := by
  apply Finset.measurable_fun_prod
  intro j _
  by_cases h : j = i
  · simp only [term,ite_eq_left h,density]
    fun_prop
  · simp only [term,ite_eq_right h,sheet,turned,side]
    fun_prop

theorem term_density_cont {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (density k) t := by
  unfold density
  apply ContinuousAt.mul
  · exact Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
      (Complex.ofReal_mem_slitPlane.mpr ht.1)
  · refine ContinuousAt.cpow (by fun_prop) continuousAt_const ?_
    rw [← ofReal_one,← ofReal_sub]
    exact Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr ht.2)

theorem term_cont {t : ℝ} (hQ : Good Q) (ht : t ∈ Icc (0:ℝ) 1)
    (h : (j = i → t ∈ Ioo (0:ℝ) 1) ∧ (j ≠ i → side Q i j t ≠ 0)) :
    ContinuousAt (fun p : (Fin (k+1) → ℂ) × ℝ => term i p.1 p.2 j) (Q,t) := by
  by_cases e : j = i
  · simp only [term,ite_eq_left e]
    exact (term_density_cont (h.1 e)).comp_of_eq continuousAt_snd rfl
  · simp only [term,ite_eq_right e]
    exact sheet_cont hQ ht.1 (h.2 e)

theorem side_zero {t : ℝ} (h : side Q i j t = 0) :
    exp (Q j) = (t:ℂ)*exp (Q i) := by
  rw [side,sub_eq_zero,exp_sub,← mul_div_assoc] at h
  simpa using (eq_div_iff (exp_ne_zero (Q j))).mp h

end
end HeunSpectralTrees.LowRadial
