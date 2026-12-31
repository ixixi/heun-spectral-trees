module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Inversion of a one-dimensional chart with parameters -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : E × ℂ → ℂ} {p : E} {x : ℂ}

def chartMap (F : E × ℂ → ℂ) (q : E × ℂ) : E × ℂ := (q.1,F q)

theorem analytic_chartMap (hf : AnalyticAt ℂ F (p,x)) :
    AnalyticAt ℂ (chartMap F) (p,x) := by
  exact ((ContinuousLinearMap.fst ℂ E ℂ).analyticAt _).prod hf

theorem injective_chart_tangent (hf : AnalyticAt ℂ F (p,x))
    (hn : deriv (fun z => F (p,z)) x ≠ 0) :
    Function.Injective (fderiv ℂ (chartMap F) (p,x)) := by
  let L := fderiv ℂ (chartMap F) (p,x)
  have hd := (analytic_chartMap hf).differentiableAt.hasFDerivAt
  have h₁ : (ContinuousLinearMap.fst ℂ E ℂ).comp L = ContinuousLinearMap.fst ℂ E ℂ :=
    hd.fst.unique (hasFDerivAt_fst (𝕜 := ℂ))
  have h₂ : (L (0,1)).2 = deriv (fun z => F (p,z)) x := by
    have h : HasDerivAt (fun z => (p,z)) (0,1) x :=
      (hasDerivAt_const x p).prodMk (hasDerivAt_id' x)
    have hh := hd.comp_hasDerivAt x h
    exact ((hasFDerivAt_snd (𝕜 := ℂ)).comp_hasDerivAt x hh).deriv.symm
  apply (injective_iff_map_eq_zero L.toLinearMap).mpr
  rintro ⟨v,w⟩ hv
  change L (v,w) = 0 at hv
  have hv' : v = 0 := by
    change ContinuousLinearMap.fst ℂ E ℂ (v,w) = 0
    rw [← h₁,ContinuousLinearMap.comp_apply,hv,map_zero]
  subst v
  have hw : w = 0 := by
    rw [show ((0:E),w) = w • ((0:E),(1:ℂ)) by simp, map_smul] at hv
    exact (smul_eq_zero.mp hv).resolve_right (fun h => hn (by rw [← h₂,h]; rfl))
  subst w
  rfl

theorem analytic_chart_inverse [FiniteDimensional ℂ E] [CompleteSpace E]
    (hf : AnalyticAt ℂ F (p,x)) (hn : deriv (fun z => F (p,z)) x ≠ 0) :
    ∃ G : E × ℂ → ℂ, G (p,F (p,x)) = x ∧ AnalyticAt ℂ G (p,F (p,x)) ∧
      (∀ᶠ q in 𝓝 (p,x), G (q.1,F q) = q.2) ∧
      ∀ᶠ q in 𝓝 (p,F (p,x)), F (q.1,G q) = q.2 := by
  let L := (fderiv ℂ (chartMap F) (p,x)).toLinearMap
  have hi : Function.Injective L := injective_chart_tangent hf hn
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  let e := (LinearEquiv.ofBijective L ⟨hi,hs⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt (chartMap F) e.toContinuousLinearMap (p,x) :=
    (analytic_chartMap hf).hasStrictFDerivAt
  let R := hd.toOpenPartialHomeomorph (chartMap F)
  have hp : (p,x) ∈ R.source := hd.mem_toOpenPartialHomeomorph_source
  have hR : AnalyticAt ℂ R.symm (chartMap F (p,x)) :=
    R.analyticAt_symm' (i := e) hp (analytic_chartMap hf) rfl
  refine ⟨Prod.snd ∘ R.symm,congrArg Prod.snd (R.left_inv hp),
    (ContinuousLinearMap.snd ℂ E ℂ).analyticAt _ |>.comp hR,?_,?_⟩
  · filter_upwards [R.open_source.mem_nhds hp] with q hq
    exact congrArg Prod.snd (R.left_inv hq)
  · filter_upwards [R.open_target.mem_nhds (R.map_source hp)] with q hq
    have h : chartMap F (R.symm q) = q := R.right_inv hq
    have h₁ := congrArg Prod.fst h
    change (R.symm q).1 = q.1 at h₁
    change F (q.1,(R.symm q).2) = q.2
    rw [← h₁]
    have h₂ := congrArg Prod.snd h
    exact h₂

end HeunSpectralTrees.Geometry
