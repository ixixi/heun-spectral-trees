module

public import HeunSpectralTrees.Selection.RankRestriction
import Mathlib.Tactic.Ring

/-!
# Rank of differences on each affine section of the scaling action
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Set
open scoped Classical
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : κ → ℂ} {A : ι → (κ → ℂ) → ℂ}

def actionDifferences (A : ι → (κ → ℂ) → ℂ) (i : ι) (Y : κ → ℂ) (j : {j // j ≠ i}) :=
  A j.val Y - A i Y

theorem analytic_differences (ha : ∀ i, AnalyticAt ℂ (A i) X) (i : ι) :
    AnalyticAt ℂ (actionDifferences A i) X :=
  AnalyticAt.pi fun j : {j // j ≠ i} ↦ (ha j.val).sub (ha i)

omit [Fintype ι] in
theorem differences_derivative (ha : ∀ i, AnalyticAt ℂ (A i) X)
    (i : ι) (v : κ → ℂ) (j : {j // j ≠ i}) :
    fderiv ℂ (actionDifferences A i) X v j =
      fderiv ℂ (A j.val) X v - fderiv ℂ (A i) X v := by
  unfold actionDifferences
  rw [fderiv_pi (φ := fun j : {j // j ≠ i} ↦ fun x ↦ A j.val x - A i x)
    (fun j ↦ (ha j.val).differentiableAt.sub (ha i).differentiableAt)]
  change fderiv ℂ (fun x ↦ A j.val x - A i x) X v = _
  rw [fderiv_fun_sub (ha j.val).differentiableAt (ha i).differentiableAt]
  rfl

omit [Fintype ι] in
theorem differences_section (ha : ∀ i, AnalyticAt ℂ (A i) X)
    (hs : Function.Surjective (fun v : κ → ℂ ↦ fun i ↦ fderiv ℂ (A i) X v))
    {T : κ → ℂ} (ht : ∀ i, fderiv ℂ (A i) X T = 1) (i : ι)
    (l : κ) (hl : T l ≠ 0) :
    fderiv ℂ (actionDifferences A i) X T = 0 ∧
    ∀ y : {j // j ≠ i} → ℂ, ∃ v : κ → ℂ, v l = 0 ∧
       fderiv ℂ (actionDifferences A i) X v = y := by
  have hz : fderiv ℂ (actionDifferences A i) X T = 0 := by
    funext j
    rw [differences_derivative ha,ht,ht,sub_self]
    rfl
  refine ⟨hz,?_⟩
  intro y
  let Y := fun j ↦ if h : j ≠ i then y ⟨j,h⟩ else 0
  obtain ⟨u,hu⟩ := hs Y
  have h (j) : fderiv ℂ (A j) X u = Y j := congrFun hu j
  refine ⟨u - (u l / T l) • T,?_,?_⟩
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hl,sub_self]
  · rw [map_sub,map_smul,hz,smul_zero,sub_zero]
    funext j
    rw [differences_derivative ha,h,h]
    simp [Y,j.property]

end HeunSpectralTrees.Selection
