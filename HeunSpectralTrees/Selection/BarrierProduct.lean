module

public import HeunSpectralTrees.Selection.RankSimilarity
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-!
# The homogeneous product on the configuration of simple nonzero roots
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {X : Fin (k+1) → ℂ}

def rootPairs (k : ℕ) := Finset.univ.filter (fun ij : Fin (k+1) × Fin (k+1) ↦ ij.1 < ij.2)

def barrierDegree (k : ℕ) := k+1 + (rootPairs k).card

def divisorProduct (X : Fin (k+1) → ℂ) : ℂ :=
  (∏ i, X i) * ∏ ij ∈ rootPairs k, (X ij.1 - X ij.2)

def weightedRoots (X : Fin (k+1) → ℂ) : EuclideanSpace ℂ (Fin (k+1)) :=
  (EuclideanSpace.equiv _ _).symm (divisorProduct X • X)

theorem divisor_ne_zero :
    divisorProduct X ≠ 0 ↔ (∀ i, X i ≠ 0) ∧ Function.Injective X := by
  rw [divisorProduct,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,forall_true_left,rootPairs,Finset.mem_filter,true_and,sub_ne_zero]
  refine and_congr_right fun _ ↦ ⟨?_,fun hi ij h ↦ hi.ne h.ne⟩
  intro h i j he
  rcases lt_trichotomy i j with h'|h'|h'
  · exact (h (i,j) h' he).elim
  · exact h'
  · exact (h (j,i) h' he.symm).elim

theorem divisor_analytic (X : Fin (k+1) → ℂ) : AnalyticAt ℂ divisorProduct X := by
  have hc (i : Fin (k+1)) : AnalyticAt ℂ (fun Y : Fin (k+1) → ℂ ↦ Y i) X :=
    (ContinuousLinearMap.proj i : (Fin (k+1) → ℂ) →L[ℂ] ℂ).analyticAt X
  exact (Finset.univ.analyticAt_fun_prod fun i _ ↦ hc i).mul
    ((rootPairs k).analyticAt_fun_prod fun ij _ ↦ (hc ij.1).sub (hc ij.2))

theorem divisor_homogeneous (X : Fin (k+1) → ℂ) (b : ℂ) :
    divisorProduct (b • X) = b ^ barrierDegree k * divisorProduct X := by
  simp only [divisorProduct,Pi.smul_apply,smul_eq_mul,← mul_sub,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    barrierDegree,pow_add]
  ring

theorem weightedRoots_analytic (X : Fin (k+1) → ℂ) : AnalyticAt ℂ weightedRoots X := by
  let L : (Fin (k+1) → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin (k+1)) :=
    (EuclideanSpace.equiv _ _).symm.toContinuousLinearMap
  exact (L.analyticAt (divisorProduct X • X)).comp (f := fun Y ↦ divisorProduct Y • Y)
    ((divisor_analytic X).smul analyticAt_id)

theorem weightedRoots_homogeneous (X : Fin (k+1) → ℂ) (b : ℂ) :
    weightedRoots (b • X) = b ^ (barrierDegree k + 1) • weightedRoots X := by
  unfold weightedRoots
  rw [divisor_homogeneous,← map_smul,smul_smul,smul_smul,pow_succ]
  congr 2
  ring

theorem weightedRoots_ne_zero : weightedRoots X ≠ 0 ↔ divisorProduct X ≠ 0 := by
  rw [weightedRoots,ne_eq,EmbeddingLike.map_eq_zero_iff,smul_eq_zero,not_or]
  refine ⟨And.left,fun h ↦ ⟨h,?_⟩⟩
  intro he
  exact (divisor_ne_zero.mp h).1 0 (congrFun he 0)

end HeunSpectralTrees.Selection
