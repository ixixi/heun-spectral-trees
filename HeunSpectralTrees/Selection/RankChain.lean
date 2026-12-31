module

public import HeunSpectralTrees.Selection.RankSpeed
import Mathlib.Tactic.FieldSimp

/-!
# Variations of a chart evaluated at an analytically continued sample
-/

@[expose] public section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p v : Marked k} {s : ℝ} {γ : ℝ → ℂ}
    {U : Marked k × ℂ → ℂ} {g : Marked k → ℂ}

theorem chart_chain (hg : AnalyticAt ℂ g p) (hu : AnalyticAt ℂ U (p,g p)) (v : Marked k) :
    HasDerivAt (fun x : ℂ ↦ U (p+x • v,g (p+x • v)))
      (parameterPartial U p v (g p) + verticalPartial U p (g p) * fderiv ℂ g p v) 0 := by
  have h := marked_line p v
  have ht := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)
  have hh := hu.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (h.prodMk ht) (by simp)
  rw [show (v,fderiv ℂ g p v) = (v,(0:ℂ)) + (fderiv ℂ g p v) • ((0:Marked k),(1:ℂ)) by
    simp,map_add,map_smul,smul_eq_mul,mul_comm (fderiv ℂ g p v),← vertical_partial hu] at hh
  exact hh

theorem speed_chain (hg : AnalyticAt ℂ g p) (hbase : g p = γ s)
    (hu : AnalyticAt ℂ U (p,γ s)) (hn : chartSpeed U p γ s ≠ 0) (v : Marked k) :
    HasDerivAt (fun x : ℂ ↦ U (p+x • v,g (p+x • v)))
      (chartSpeed U p γ s * (sampleShift U p v γ s + fderiv ℂ g p v / deriv γ s)) 0 := by
  have h := chart_chain hg (U := U) (by rw [hbase]; exact hu) v
  rw [hbase] at h
  rw [sampleShift,mul_add,mul_div_cancel₀ _ hn,chartSpeed, mul_assoc,
    mul_div_cancel₀ _ (right_ne_zero_of_mul hn)]
  exact h

end HeunSpectralTrees.Selection
