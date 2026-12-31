module

public import HeunSpectralTrees.Geometry.JointCone
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Parameter derivatives and the vertical derivative in a moving chart
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p v : Marked k} {z : ℂ} {U : Marked k × ℂ → ℂ}

def parameterPartial (U : Marked k × ℂ → ℂ) (p v : Marked k) (z : ℂ) : ℂ :=
  fderiv ℂ U (p,z) (v,0)

def verticalPartial (U : Marked k × ℂ → ℂ) (p : Marked k) (z : ℂ) : ℂ :=
  deriv (fun w ↦ U (p,w)) z

theorem marked_line (p v : Marked k) :
    HasDerivAt (fun x : ℂ ↦ p + x • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add p

theorem parameter_partial (h : AnalyticAt ℂ U (p,z)) (v : Marked k) :
    HasDerivAt (fun x : ℂ ↦ U (p + x • v,z)) (parameterPartial U p v z) 0 :=
  h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((marked_line p v).prodMk (hasDerivAt_const 0 z)) (by simp)

theorem vertical_partial (h : AnalyticAt ℂ U (p,z)) :
    verticalPartial U p z = fderiv ℂ U (p,z) (0,1) :=
  (h.differentiableAt.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z p).prodMk (hasDerivAt_id' z))).deriv

theorem mixed_partial (h : AnalyticAt ℂ U (p,z)) (v : Marked k) :
    HasDerivAt (fun x : ℂ ↦ verticalPartial U (p+x • v) z)
      (deriv (parameterPartial U p v) z) 0 ∧
    DifferentiableAt ℂ (parameterPartial U p v) z := by
  let A := fderiv ℂ (fderiv ℂ U) (p,z)
  have hu := h.fderiv.differentiableAt.hasFDerivAt
  have hz : HasDerivAt (parameterPartial U p v) (A (0,1) (v,0)) z := by
    have hh := (hu.comp_hasDerivAt z ((hasDerivAt_const z p).prodMk (hasDerivAt_id' z))).clm_apply
      (hasDerivAt_const z (v,(0:ℂ)))
    simp only [map_zero,add_zero] at hh
    exact hh
  refine ⟨?_,hz.differentiableAt⟩
  have hh := ((marked_line p v).prodMk (hasDerivAt_const (0:ℂ) z))
  have he : (p,z) = (p + (0:ℂ) • v,z) := by simp
  have hm := (hu.comp_hasDerivAt_of_eq 0 hh he).clm_apply
    (hasDerivAt_const 0 ((0:Marked k),(1:ℂ)))
  simp only [map_zero,add_zero] at hm
  rw [hz.deriv]
  change HasDerivAt _ (fderiv ℂ (fderiv ℂ U) (p,z) (0,1) (v,0)) 0
  rw [h.contDiffAt.isSymmSndFDerivAt_of_omega.eq]
  refine hm.congr_of_eventuallyEq ?_
  have ht := hh.continuousAt.tendsto
  rw [← he] at ht
  filter_upwards [ht.eventually h.eventually_analyticAt] with x hx
  exact vertical_partial hx

end HeunSpectralTrees.Selection
