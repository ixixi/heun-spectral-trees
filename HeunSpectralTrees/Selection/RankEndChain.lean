module

public import HeunSpectralTrees.Selection.RankEndChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Chain rule for the full action on the last chart
-/

@[expose] public section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : Marked k} {P : Marked k × ℂ → ℂ}
    {g F : Marked k → ℂ} {s : ℝ} {L : ℂ → ℂ}

theorem end_log_chain_algebra {z E G A B : ℂ} (hz : z ≠ 0) (hE : E ≠ 0) :
    -((z⁻¹*E)⁻¹ * ((-G/z^2)*E + z⁻¹*(E*(A+(B-1)/z⁻¹*(-G/z^2))))) =
      B/z*G - A := by
  field_simp
  ring

theorem end_log_chain (hg : AnalyticAt ℂ g p) (hz : g p ≠ 0)
    (hp : AnalyticAt ℂ P (p,(g p)⁻¹))
    (he : HasDerivAt (fun w ↦ P (p,w))
      (dslope (endFactor k (rootPolynomial p.1) p.2) 0 (g p)⁻¹) (g p)⁻¹)
    (hL : HasDerivAt L (endMap (fun z ↦ P (p,z)) (g p)⁻¹)⁻¹
      (endMap (fun z ↦ P (p,z)) (g p)⁻¹))
    (hF : AnalyticAt ℂ F p)
    (hdef : F = (fun q ↦ -L (endMap (fun z ↦ P (q,z)) (g q)⁻¹) - (s:ℂ))) (v : Marked k) :
    fderiv ℂ F p v = endDifferential k (rootPolynomial p.1) p.2 (g p) *
      fderiv ℂ g p v - parameterPartial P p v (g p)⁻¹ := by
  have h := marked_line p v
  have hv := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)
  have hv' := (hg.inv hz).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)
  have ht := hv.inv (by simp [hz])
  have hG := hv'.unique ht
  simp only [Function.comp_apply,zero_smul,add_zero] at hG
  have hD := chart_chain (hg.inv hz) hp v
  have hi := hv'.fun_mul hD.cexp
  have hl := hL.comp_of_eq 0 hi (by simp [endMap])
  have hf := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)
  rw [hdef] at hf
  have hh := hf.unique (hl.neg.sub_const (s:ℂ))
  have hV : verticalPartial P p (g p)⁻¹ =
      (endFactor k (rootPolynomial p.1) p.2 (g p)⁻¹-1) / (g p)⁻¹ := by
    rw [verticalPartial,he.deriv,dslope_of_ne _ (inv_ne_zero hz),slope_def_field,
      endFactor_zero k (monic_rootPolynomial p.1),sub_zero]
  rw [hdef]
  refine hh.trans ?_
  simp only [Function.comp_apply,zero_smul,add_zero,hG,Pi.inv_apply,hV,endMap]
  exact end_log_chain_algebra hz (Complex.exp_ne_zero _)

end HeunSpectralTrees.Selection
