module

public import HeunSpectralTrees.Geometry.FlatUpper
import Mathlib.Tactic.Ring

/-! # Straight competitors in arbitrary inverse chart domains -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set

variable {k : ℕ} {Q : Polynomial ℂ} {t x y : ℂ} {G : ℂ → ℂ}

/-- Only regularity on the closed segment is needed. -/
theorem flat_inverse_segment (hG : ∀ u ∈ segment ℝ x y,
    AnalyticAt ℂ G u ∧ density k Q t (G u) * ‖deriv G u‖ = 1) :
    distanceTo k Q t (G x) {G y} ≤ ‖y-x‖ := by
  let U := fun s : ℂ => x + s * (y-x)
  let p := fun s : ℝ => G (U s)
  let v := fun s : ℝ => deriv G (U s) * (y-x)
  have hu (s : ℝ) (hs : s ∈ Icc 0 1) : U s ∈ segment ℝ x y := by
    refine ⟨1-s,s,sub_nonneg.mpr hs.2,hs.1,sub_add_cancel 1 s,?_⟩
    rw [Complex.real_smul,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
    unfold U
    ring
  have hp (s : ℝ) (hs : s ∈ Icc 0 1) : HasDerivAt p (v s) s := by
    have hd : HasDerivAt U (y-x) (s:ℂ) := by
      simpa only [one_mul] using (((hasDerivAt_id' (s:ℂ)).mul_const (y-x)).const_add x)
    exact (((hG _ (hu _ hs)).1.differentiableAt.hasDerivAt).comp (s:ℂ) hd).comp_ofReal
  have hv : ContinuousOn v (Icc 0 1) := by
    have hc : Continuous (fun s : ℝ => U s) := by unfold U; fun_prop
    intro s hs
    exact (((hG _ (hu _ hs)).1.deriv.continuousAt.comp'
      (f := fun s : ℝ => U s) (hc.continuousAt (x := s))).mul_const _).continuousWithinAt
  have hh (s : ℝ) (hs : s ∈ Icc 0 1) : density k Q t (p s) * ‖v s‖ = ‖y-x‖ := by
    unfold p v
    rw [norm_mul,← mul_assoc,(hG _ (hu _ hs)).2,one_mul]
  have h := distanceTo_le k Q t (path_of_deriv hv hp hh)
  simpa [p,U] using h

end HeunSpectralTrees.Geometry
