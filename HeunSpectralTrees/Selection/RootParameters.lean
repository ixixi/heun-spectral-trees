module

public import HeunSpectralTrees.Geometry.Labelled
public import HeunSpectralTrees.Selection.Parameters
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Passing from labelled roots to coefficient parameters
-/

@[expose] public noncomputable section

open Polynomial Filter Topology
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ}

def coefficientsOfRoots (ξ : Fin (k+1) → ℂ) (j : Fin (k+1)) : ℂ :=
  (rootPolynomial ξ).coeff j

theorem monicPolynomial_coefficientsOfRoots (ξ : Fin (k+1) → ℂ) :
    monicPolynomial (coefficientsOfRoots ξ) = rootPolynomial ξ :=
  monicPolynomial_of_coeff (natDegree_rootPolynomial ξ) (monic_rootPolynomial ξ)

theorem coefficientsOfRoots_surjective (k : ℕ) :
    Function.Surjective (coefficientsOfRoots (k := k)) := by
  intro a
  obtain ⟨ξ,hξ⟩ := exists_root_labels (monicPolynomial_degree a)
  refine ⟨ξ,funext fun j ↦ ?_⟩
  rw [coefficientsOfRoots,rootPolynomial_of_monic (monicPolynomial_monic a) hξ]
  rw [monicPolynomial_coeff,dite_eq_left j.isLt]

theorem analyticAt_coefficientsOfRoots (ξ : Fin (k+1) → ℂ) :
    AnalyticAt ℂ coefficientsOfRoots ξ := by
  have h (S : Finset (Fin (k+1))) (j : ℕ) : AnalyticAt ℂ
      (fun η : Fin (k+1) → ℂ ↦ (∏ i ∈ S, (X-C (η i))).coeff j) ξ := by
    induction S using Finset.induction_on generalizing j with
    | empty => simp only [Finset.prod_empty]; exact analyticAt_const
    | @insert i S hi ih =>
      simp only [Finset.prod_insert hi,coeff_mul]
      apply Finset.analyticAt_fun_sum
      intro l _
      refine AnalyticAt.mul ?_ (ih _)
      simp only [coeff_sub, coeff_C]
      by_cases hl : l.1 = 0
      · simp only [hl,ite_true]
        exact analyticAt_const.sub ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt ξ)
      · simp only [hl,ite_false]
        exact analyticAt_const
  exact AnalyticAt.pi (fun j ↦ h Finset.univ j)

theorem continuous_coefficientsOfRoots (k : ℕ) :
    Continuous (coefficientsOfRoots (k := k)) :=
  continuous_iff_continuousAt.mpr fun ξ ↦ (analyticAt_coefficientsOfRoots ξ).continuousAt

def jointOfRoots (p : JointPoint k) : JointPoint k := (coefficientsOfRoots p.1,p.2)

theorem analyticAt_jointOfRoots (x : JointPoint k) : AnalyticAt ℂ jointOfRoots x :=
  ((analyticAt_coefficientsOfRoots x.1).comp analyticAt_fst).prod analyticAt_snd

end HeunSpectralTrees.Selection
