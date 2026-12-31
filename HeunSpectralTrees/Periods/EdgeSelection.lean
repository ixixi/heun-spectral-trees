module

public import HeunSpectralTrees.Periods.TwoRay
public import HeunSpectralTrees.Periods.HarmonicGap
public import HeunSpectralTrees.Periods.RotationEdge

/-! # The ordinary edges of the selected spectral tree -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {A B : ℂ → ℂ}
    {μ : ProbabilityMeasure ℂ} {c : ℝ} {E : Set ℂ}

theorem tree_near_regular (ht : Q.eval t ≠ 0) :
    ∀ᶠ z in 𝓝 t, z ∈ spectralTree k Q ↔ IsTie k Q z := by
  filter_upwards [(Q.continuous.continuousAt (x := t)).eventually_ne ht] with z hz
  refine ⟨?_,fun h => Or.inr ⟨hz,h⟩⟩
  rintro (h|h)
  · exact False.elim (hz (mem_roots'.mp (Multiset.mem_toFinset.mp h)).2)
  · exact h.2

theorem tree_arc (ht : Q.eval t ≠ 0) (h : TwoBranches k Q t γ δ A B)
    (he : E ⊆ spectralTree k Q) : analyticArcAt E t := by
  obtain ⟨w,_,hw,hl,hr⟩ := regular_action_chart h.left h.right h.different
  obtain ⟨r,h₀,hu⟩ := Metric.eventually_nhds_iff.mp (hw.eventually_analyticAt.and hl)
  have hf : ContinuousAt (actionChart A B t) t :=
    ((h.left.sub h.right).sub analyticAt_const).continuousAt
  have hft : Tendsto (actionChart A B t) (𝓝 t) (𝓝 0) := by
    simpa [actionChart] using hf.tendsto
  apply analyticArcAt.of_coordinate (L := actionChart A B t) (w := w) (r := r)
    (fun _ hz => (hu hz).1) (fun _ hz => (hu hz).2)
  filter_upwards [hr,hft.eventually (ball_mem_nhds _ h₀),h.tie,
    tree_near_regular (k := k) ht] with z hz hv hh hh'
  intro h'
  exact ⟨hv,by simp [actionChart,h.equal,hh.mp (hh'.mp (he h'))],hz⟩

theorem ordinary_rotation (hd : Q.natDegree = 4) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < 3)
    (he : ∀ t ∈ E, ∃ γ δ, PairAt 3 Q t γ δ) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ b : ℂ, ‖b‖ = 1 → b ∉ D →
      (b * ·) '' E ⊆ spectralTree 3 (Q.scaleRoots b) ∧
      (rotationLocus 3 Q b E).Countable := by
  have hs : E ⊆ spectralTree 3 Q := by
    intro t ht
    obtain ⟨γ,δ,h⟩ := he t ht
    exact Or.inr ⟨h.regular,γ,δ,h.first,h.second,fun e => h.distinct (congrArg
      (fun η => rayMoment η t) e)⟩
  apply quartic_rotation_locus hd hs
  intro t ht
  obtain ⟨γ,δ,h⟩ := he t ht
  obtain ⟨A,B,hb⟩ := two_branches (by decide) hd hQ hm h
  exact tree_arc h.regular hb hs

theorem selected_measure (hs : IsCompact (μ : Measure ℂ).support)
    (he : logKernel μ =ᶠ[𝓝 t] fun z => metricHeight k Q z - c)
    (h : TwoBranches k Q t γ δ A B) :
    ∃ (w : ℂ → ℂ) (r d : ℝ), 0 < r ∧ 0 < d ∧ w 0 = t ∧
      AnalyticOnNhd ℂ w (ball 0 r) ∧ LeftInvOn (actionChart A B t) w (ball 0 r) ∧
      (∀ u ∈ Ioo (-r) r, (A (edgeCurve w u)-B (edgeCurve w u)).re = 0 ∧
        (A (edgeCurve w u)-B (edgeCurve w u)).im = (A t-B t).im + u ∧
        (deriv A (edgeCurve w u) - deriv B (edgeCurve w u)) * deriv (edgeCurve w) u = I ∧
        ‖deriv A (edgeCurve w u) - deriv B (edgeCurve w u)‖ * ‖deriv (edgeCurve w) u‖ = 1) ∧
      (ENNReal.ofReal (2*Real.pi) • (μ : Measure ℂ)).restrict (ball t d) =
        ((volume.restrict (Ioo (-r) r)).map (edgeCurve w)).restrict (ball t d) := by
  have hn : logKernel μ =ᶠ[𝓝 t] fun z => max (-(A z).re) (-(B z).re)-c := by
    filter_upwards [he,h.height] with z hz h'
    rw [hz,h']
  exact jump_measure hs h.equal h.left h.right h.different (two_branch_gap hs h.left h.right hn) hn

end HeunSpectralTrees.Periods
