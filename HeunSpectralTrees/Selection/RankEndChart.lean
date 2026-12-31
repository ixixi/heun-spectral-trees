module

public import HeunSpectralTrees.Selection.RankHistory
public import HeunSpectralTrees.Geometry.EndMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The partial derivative of a normalized flat coordinate on the end
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : Marked k} {z c : ℂ} {P : Marked k × ℂ → ℂ}

def rankEndChart (P : Marked k × ℂ → ℂ) (c : ℂ) (q : Marked k × ℂ) :=
  Complex.log (q.2/c) - P (q.1,q.2⁻¹)

theorem rank_end_chart (hc : c ≠ 0) (hz : z ≠ 0) (hs : z/c ∈ Complex.slitPlane)
    (hp : AnalyticAt ℂ P (p,z⁻¹))
    (he : HasDerivAt (fun w ↦ P (p,w)) (dslope (endFactor k (rootPolynomial p.1) p.2) 0 z⁻¹) z⁻¹) :
    AnalyticAt ℂ (rankEndChart P c) (p,z) ∧
    verticalPartial (rankEndChart P c) p z = endDifferential k (rootPolynomial p.1) p.2 z ∧
    ∀ v, parameterPartial (rankEndChart P c) p v z = -parameterPartial P p v z⁻¹ := by
  have hf := (ContinuousLinearMap.fst ℂ (Marked k) ℂ).analyticAt (p,z)
  have hg := (ContinuousLinearMap.snd ℂ (Marked k) ℂ).analyticAt (p,z)
  have ha : AnalyticAt ℂ (rankEndChart P c) (p,z) :=
    ((hg.div analyticAt_const hc).clog hs).sub
      (hp.comp (f := fun q : Marked k × ℂ ↦ (q.1,q.2⁻¹)) (hf.prod (hg.inv hz)))
  refine ⟨ha,?_,?_⟩
  · have hd := (((hasDerivAt_id' z).div_const c).clog hs).sub (he.comp z (hasDerivAt_inv hz))
    unfold verticalPartial rankEndChart
    refine hd.deriv.trans ?_
    rw [dslope_of_ne _ (inv_ne_zero hz),slope_def_field,
      endFactor_zero k (monic_rootPolynomial p.1),sub_zero,endDifferential]
    field_simp
    ring
  · intro v
    have h := (parameter_partial hp v).const_sub (Complex.log (z/c))
    exact (parameter_partial ha v).unique h

theorem rank_end_window (hz : z ≠ 0)
    (hp : ∀ᶠ q in 𝓝 (p,z⁻¹), AnalyticAt ℂ P q ∧
      HasDerivAt (fun w ↦ P (q.1,w))
        (dslope (endFactor k (rootPolynomial q.1.1) q.1.2) 0 q.2) q.2) :
    ∀ᶠ q in 𝓝 (p,z), q.2 ≠ 0 ∧ AnalyticAt ℂ (rankEndChart P z) q ∧
      verticalPartial (rankEndChart P z) q.1 q.2 =
        endDifferential k (rootPolynomial q.1.1) q.1.2 q.2 ∧
      ∀ v, parameterPartial (rankEndChart P z) q.1 v q.2 = -parameterPartial P q.1 v q.2⁻¹ := by
  have h₀ : z/z ∈ Complex.slitPlane := by rw [div_self hz]; exact Complex.one_mem_slitPlane
  have hi : ContinuousAt (fun q : Marked k × ℂ ↦ (q.1,q.2⁻¹)) (p,z) :=
    continuous_fst.continuousAt.prodMk_nhds (continuous_snd.continuousAt.inv₀ hz)
  have hs : ContinuousAt (fun q : Marked k × ℂ ↦ q.2 / z) (p,z) :=
    continuous_snd.continuousAt.div_const _
  filter_upwards [hi.eventually hp,hs.eventually (Complex.isOpen_slitPlane.mem_nhds h₀),
    (continuous_snd.continuousAt (x := (p,z))).eventually_ne hz] with q h hq hn
  exact ⟨hn,rank_end_chart hz hn hq h.1 h.2⟩

end HeunSpectralTrees.Selection
