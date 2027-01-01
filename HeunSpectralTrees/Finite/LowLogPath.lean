module

import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
public import HeunSpectralTrees.Finite.LowContinuation
public import HeunSpectralTrees.LowRadial.Tube
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-! # Simultaneous logarithms along a path of ordered tips -/

namespace HeunSpectralTrees.Finite.Low

open Set LowRadial Complex
open scoped Real

noncomputable section

variable {k : ℕ} {X Q : ℝ → Fin (k+1) → ℂ}

theorem log_path (hc : ContinuousOn X (Icc 0 1))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, ∀ j, X t j ≠ 0)
    (hi : ∀ j, exp (regular k j) = X 0 j) :
    ∃ Q : ℝ → Fin (k+1) → ℂ, Continuous Q ∧ Q 0 = regular k ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ j, exp (Q t j) = X t j := by
  let p (t : ℝ) := max 0 (min 1 t)
  have hp : Continuous p := by unfold p; fun_prop
  have ht (t : ℝ) : p t ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have he (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : p t = t := by
    dsimp only [p]
    rw [min_eq_right h.2,max_eq_right h.1]
  have he₀ := he 0 (left_mem_Icc.mpr zero_le_one)
  have cont : Continuous (X ∘ p) := hc.comp_continuous hp ht
  let F (i : Fin (k+1)) : C(ℝ, ℂ) :=
    ⟨fun t => X (p t) i,(continuous_apply i).comp cont⟩
  have h (i) : exp (regular k i) = F i 0 := (hi i).trans (by change X 0 i = X (p 0) i;rw [he₀])
  choose g hg using fun i => (isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (F i) (h i) (fun t => hn _ (ht t) i)).exists
  refine ⟨fun t i => g i t,continuous_pi (fun i => (g i).continuous),funext (fun i => (hg i).1),?_⟩
  intro t ht' i
  change exp (g i t) = X t i
  exact (congrFun (hg i).2 t).trans (by change X (p t) i = _; rw [he t ht'])

theorem gap_continuous (hc : Continuous Q) (i : Fin (k+1)) :
    Continuous (fun t => gap (Q t) i) := by
  unfold gap
  split_ifs <;> fun_prop

end
end HeunSpectralTrees.Finite.Low
