module

public import HeunSpectralTrees.Periods.IntegralEnvelope
public import HeunSpectralTrees.Periods.Separated

/-! # The selected integral germs on both sides of an ordinary edge and off the tree -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {A B : ℂ → ℂ}
    {μ : ProbabilityMeasure ℂ} {c : ℝ}

theorem sides_of_pair (hs : IsCompact (μ : Measure ℂ).support)
    (he : logKernel μ =ᶠ[𝓝 t] fun z => metricHeight k Q z - c)
    (h : TwoBranches k Q t γ δ A B) :
    ∀ᶠ z in 𝓝 t, ((A z).re < (B z).re → cauchy μ z = -deriv A z) ∧
      ((B z).re < (A z).re → cauchy μ z = -deriv B z) := by
  have hh : logKernel μ =ᶠ[𝓝 t] fun z => max (-(A z).re) (-(B z).re)-c := by
    filter_upwards [he,h.height] with z hz hz'
    rw [hz,hz']
  filter_upwards [h.left.eventually_analyticAt,h.right.eventually_analyticAt,
    two_branch_gap hs h.left h.right hh,eventually_eventually_nhds.mpr hh] with z ha hb hn he'
  refine ⟨fun h₁ => winning_branch hs (hn h₁.ne) ha hb h₁ he',?_⟩
  intro h₂
  apply winning_branch (c := c) hs (hn h₂.ne') hb ha h₂
  filter_upwards [he'] with w hw
  rw [hw,max_comm]

theorem integral_at_ordinary_point (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : ordinaryPoint k Q t)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : logKernel μ =ᶠ[𝓝 t] fun z => metricHeight k Q z - c) :
    ∃ γ δ A B, PairAt k Q t γ δ ∧ TwoBranches k Q t γ δ A B ∧
      IntegralBranch k Q t γ A ∧ IntegralBranch k Q t δ B ∧
      (∀ᶠ z in 𝓝 t, ((A z).re < (B z).re → cauchy μ z = -deriv A z) ∧
        ((B z).re < (A z).re → cauchy μ z = -deriv B z)) ∧
    ∃ (w : ℂ → ℂ) (r d : ℝ), 0 < r ∧ 0 < d ∧ w 0 = t ∧
      AnalyticOnNhd ℂ w (ball 0 r) ∧ LeftInvOn (actionChart A B t) w (ball 0 r) ∧
      (∀ u ∈ Ioo (-r) r, (A (edgeCurve w u)-B (edgeCurve w u)).re = 0 ∧
        (A (edgeCurve w u)-B (edgeCurve w u)).im = (A t-B t).im + u ∧
        (deriv A (edgeCurve w u) - deriv B (edgeCurve w u)) * deriv (edgeCurve w) u = I ∧
        ‖deriv A (edgeCurve w u) - deriv B (edgeCurve w u)‖ * ‖deriv (edgeCurve w) u‖ = 1) ∧
      (ENNReal.ofReal (2*Real.pi) • (μ : Measure ℂ)).restrict (ball t d) =
        ((volume.restrict (Ioo (-r) r)).map (edgeCurve w)).restrict (ball t d) := by
  obtain ⟨γ,δ,h⟩ := pair_exists hk hd hQ hm ht
  obtain ⟨A,B,h₁,h₂,h₃⟩ := two_integral_branches hk hd hQ hm h
  exact ⟨γ,δ,A,B,h,h₁,h₂,h₃,sides_of_pair hs he h₁,selected_measure hs he h₁⟩

theorem integral_off_tree (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : t ∉ spectralTree k Q)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : logKernel μ =ᶠ[𝓝 t] fun z => metricHeight k Q z - c) :
    ∃ γ A, IsShortestRay k Q t γ ∧ IntegralBranch k Q t γ A ∧ AnalyticAt ℂ A t ∧
      (∀ᶠ s in 𝓝 t, cauchy μ s = -deriv A s ∧ metricHeight k Q s = -(A s).re) := by
  have hq : Q.eval t ≠ 0 := fun h => ht (Or.inl
    (Multiset.mem_toFinset.mpr (mem_roots'.mpr ⟨hQ.ne_zero,h⟩)))
  obtain ⟨F,hF,ha,_,_,hg,_⟩ := integral_variation hk hd hQ hm hq
  obtain ⟨i,_⟩ := hg.self_of_nhds.1
  have hi (j : {γ // IsShortestRay k Q t γ}) : j = i := by
    apply Subtype.ext
    by_contra hn
    exact ht (Or.inr ⟨hq,j.val,i.val,j.property,i.property,hn⟩)
  have hv : ∀ᶠ s in 𝓝 t, metricHeight k Q s = (F i s).re := by
    filter_upwards [hg] with s hh
    obtain ⟨j,hj⟩ := hh.1
    rw [hi j] at hj
    exact hj.symm
  have hb : logKernel μ =ᶠ[𝓝 t] fun z => (F i z).re - c := by
    filter_upwards [he,hv] with s h he'
    rw [h,he']
  refine ⟨i.val,-F i,i.property,hF i,(ha i).neg,?_⟩
  filter_upwards [hv,(ha i).eventually_analyticAt,eventually_eventually_nhds.mpr hb]
    with s hv' ha' hb'
  have hn := harmonic_gap hs (A := fun w => F i w - (c:ℂ)) (ha'.sub analyticAt_const)
    (by filter_upwards [hb'] with w hw; simpa only [sub_re,ofReal_re] using hw)
  refine ⟨potential_branch (c := c) hs hn ha'.neg ?_,by simp [hv']⟩
  filter_upwards [hb'] with w hw
  simpa using hw

end HeunSpectralTrees.Periods
