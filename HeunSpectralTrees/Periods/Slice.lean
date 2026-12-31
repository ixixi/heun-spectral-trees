module

public import HeunSpectralTrees.Periods.Winning
public import HeunSpectralTrees.Periods.Difference
public import HeunSpectralTrees.Selection.RankEnvelope
public import HeunSpectralTrees.Selection.Active
public import HeunSpectralTrees.Geometry.Correspondence
import Mathlib.Tactic.Ring

/-! # Relative periods at a fixed principal coefficient -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {μ : ProbabilityMeasure ℂ} {γ : ℝ → ℂ} {c : ℝ}

theorem fixed_variation (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0) :
    ∃ F : {γ // IsShortestRay k Q t γ} → ℂ → ℂ,
      (∀ γ, AnalyticAt ℂ (F γ) t) ∧
      (∀ γ, (F γ t).re = metricHeight k Q t) ∧
      (∀ γ, HasDerivAt (F γ) ((k:ℂ)⁻¹*rayMoment γ.val t) t) ∧
      (∀ᶠ s in 𝓝 t, IsGreatest (range fun γ => (F γ s).re) (metricHeight k Q s)) ∧
      (∀ γ, exp (F γ t) = terminalCoefficient γ.val) ∧
      (∀ᶠ s in 𝓝 t, IsTie k Q s ↔ ∃ i j, i ≠ j ∧
        (F i s).re = metricHeight k Q s ∧ (F j s).re = metricHeight k Q s) := by
  obtain ⟨ξ,hξ⟩ := exists_root_labels hd
  have he := rootPolynomial_of_monic hQ hξ
  subst Q
  let p : Marked k := (ξ,t)
  have : Finite {γ // RayAt p γ} := (shortestRay_count hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial p.1) hm ht).2.1
  obtain ⟨P,h₀,hp,h⟩ := selected_actions (p := p) hk hm ht
  have hv := eventually_all.mpr fun γ : {γ // RayAt p γ} ↦
    action_variation γ.property hk hm ht h₀ hp
  obtain ⟨s,hs,hs',hs₀⟩ := (h.and (hv.and (eventually_gt_atTop (0:ℝ)))).exists
  choose F g hh using fun γ : {γ // RayAt p γ} ↦ hs γ.val γ.property
  have hF := fun i => (hh i).1
  have hg := action_envelope hk hm ht hF
  let l : ℂ → Marked k := fun w => (ξ,w)
  have hl : HasDerivAt l ((0,1) : Marked k) t :=
    (hasDerivAt_const t ξ).prodMk (hasDerivAt_id' t)
  have ha : AnalyticAt ℂ l t := analyticAt_const.prod analyticAt_id
  refine ⟨fun γ => F γ ∘ l,fun γ => (hF γ).1.comp (f := l) ha,
    fun γ => (hF γ).2.2.1.self_of_nhds γ.property,?_,ha.continuousAt.eventually hg,
    fun γ => (hh γ).2.2.2.2.2.2.self_of_nhds γ.val γ.property (hh γ).2.2.1.symm,
    ha.continuousAt.eventually (selected_tie hk hm ht hs₀ hh)⟩
  intro γ
  have h := (hF γ).1.differentiableAt.hasFDerivAt.comp_hasDerivAt t hl
  rw [hs' γ _ (hF γ)] at h
  simpa only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero,one_mul] using h

theorem shortest_cauchy (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0)
    (hs : IsCompact (μ : Measure ℂ).support) (hn : t ∉ (μ : Measure ℂ).support)
    (he : logKernel μ =ᶠ[𝓝 t] fun s => metricHeight k Q s - c)
    (hγ : IsShortestRay k Q t γ) :
    cauchy μ t = (k:ℂ)⁻¹ * rayMoment γ t := by
  obtain ⟨F,_,h₀,hv,hg,_⟩ := fixed_variation hk hd hQ hm ht
  let i : {δ // IsShortestRay k Q t δ} := ⟨γ,hγ⟩
  have ha : HasFDerivAt (fun w => (F i w).re - c)
      (realPartProduct ((k:ℂ)⁻¹ * rayMoment γ t)) t :=
    (Complex.reCLM.hasFDerivAt.comp t (hv i).complexToReal_fderiv).sub_const _
  have hd' := potential_derivative hs hn
  have heq : fderiv ℝ (logKernel μ) t = fderiv ℝ (fun w => (F i w).re - c) t := by
    apply active_fderiv_eq (H := logKernel μ) hd'.differentiableAt ha.differentiableAt
    · rw [h₀ i,he.eq_of_nhds]
    filter_upwards [he,hg] with w hw hw'
    rw [hw]
    exact sub_le_sub (hw'.2 (mem_range_self i)) le_rfl
  have hh := hd'.fderiv.symm.trans (heq.trans ha.fderiv)
  apply Complex.ext
  · have hr : (cauchy μ t * 1).re = ((k:ℂ)⁻¹ * rayMoment γ t * 1).re := DFunLike.congr_fun hh 1
    simpa using hr
  · have hi : (cauchy μ t * I).re = ((k:ℂ)⁻¹ * rayMoment γ t * I).re := DFunLike.congr_fun hh I
    simpa using congrArg Neg.neg hi

end HeunSpectralTrees.Periods
