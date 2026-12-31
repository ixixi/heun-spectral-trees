module

public import HeunSpectralTrees.Main.Consequences
public import HeunSpectralTrees.Periods.GeneralPF
public import HeunSpectralTrees.Periods.RayCycle

/-! # The integral branch and the jump of the selected measure -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Selection Polynomial MeasureTheory Filter Metric Set Complex
open scoped Topology

variable {k : ℕ} (A : Operator k)

theorem RelativeIntegral.congr {Q : ℂ[X]} {t : ℂ} {F G : ℂ → ℂ}
    (h : RelativeIntegral k Q t F) (he : F =ᶠ[𝓝 t] G) :
    RelativeIntegral k Q t G := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ha,hb,hc,hd,hu,hm,h⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,_,ha,hb,hc,hd,hu,hm,he.symm.trans h⟩

theorem selected_off_tree (hk : 1 < k)
    (hn : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    (hc : IsPreconnected {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable})
    {μ : ProbabilityMeasure ℂ} (hμ : Tendsto A.spectralMeasure atTop (𝓝 μ))
    {t : ℂ} (ht : t ∉ spectralTree k (A.Q k)) :
    RelativeIntegral k (A.Q k) t (cauchy μ) ∧
    pfOperator k (A.Q k) (cauchy μ) t = -1/((k:ℂ)-1) ∧
    ∃ γ B, IsShortestRay k (A.Q k) t γ ∧ IntegralBranch k (A.Q k) t γ B ∧
      AnalyticAt ℂ B t ∧
      (∀ᶠ s in 𝓝 t, cauchy μ s = -deriv B s ∧ metricHeight k (A.Q k) s = -(B s).re) := by
  obtain ⟨ν, hw, _, he, _, _, _, _, _, hK, _⟩ := spectral_consequences A hk hn hc
  obtain rfl : μ = ν := tendsto_nhds_unique hμ hw
  have hm := Geometry.multiplicity_lt_order A.degree_top hn
  obtain ⟨γ,B,hγ,hB,h₁,h₂⟩ := integral_off_tree hk A.degree_top A.monic hm ht hK
    (EventuallyEq.of_eq he)
  have h := (hB.relative hγ A.pos A.degree_top A.monic hm).congr
    (G := cauchy μ) (h₂.mono fun _ hs => hs.1.symm)
  obtain ⟨_,_,_,hp⟩ := h.equation hk A.monic A.degree_top
  exact ⟨h,hp.self_of_nhds.2,γ,B,hγ,hB,h₁,h₂⟩

theorem selected_jump (hk : 1 < k)
    (hn : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    (hc : IsPreconnected {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable})
    {μ : ProbabilityMeasure ℂ} (hμ : Tendsto A.spectralMeasure atTop (𝓝 μ))
    {t : ℂ} (ht : ordinaryPoint k (A.Q k) t) :
    ∃ γ δ B C, PairAt k (A.Q k) t γ δ ∧ TwoBranches k (A.Q k) t γ δ B C ∧
      IntegralBranch k (A.Q k) t γ B ∧ IntegralBranch k (A.Q k) t δ C ∧
      IntegralPeriod k (A.Q k) t (fun s => (k:ℂ)*(deriv C s - deriv B s)) ∧
      (∀ᶠ z in 𝓝 t, ((B z).re < (C z).re → cauchy μ z = -deriv B z) ∧
        ((C z).re < (B z).re → cauchy μ z = -deriv C z)) ∧
    ∃ (w : ℂ → ℂ) (r d : ℝ), 0 < r ∧ 0 < d ∧ w 0 = t ∧
      AnalyticOnNhd ℂ w (ball 0 r) ∧ LeftInvOn (actionChart B C t) w (ball 0 r) ∧
      (∀ u ∈ Ioo (-r) r, (B (edgeCurve w u)-C (edgeCurve w u)).re = 0 ∧
        (B (edgeCurve w u)-C (edgeCurve w u)).im = (B t-C t).im + u ∧
        (deriv B (edgeCurve w u) - deriv C (edgeCurve w u)) * deriv (edgeCurve w) u = I ∧
        ‖deriv B (edgeCurve w u) - deriv C (edgeCurve w u)‖ * ‖deriv (edgeCurve w) u‖ = 1) ∧
      (ENNReal.ofReal (2*Real.pi) • (μ : Measure ℂ)).restrict (ball t d) =
        ((volume.restrict (Ioo (-r) r)).map (edgeCurve w)).restrict (ball t d) := by
  obtain ⟨ν, hw, _, he, _, _, _, _, _, hK, _⟩ := spectral_consequences A hk hn hc
  obtain rfl : μ = ν := tendsto_nhds_unique hμ hw
  have hm := Geometry.multiplicity_lt_order A.degree_top hn
  obtain ⟨γ,δ,B,C,h₁,h₂,hB,hC,h₃⟩ := integral_at_ordinary_point hk A.degree_top A.monic
    hm ht hK (EventuallyEq.of_eq he)
  exact ⟨γ,δ,B,C,h₁,h₂,hB,hC,
    hB.closed_difference hC h₁.first h₁.second hk A.degree_top A.monic hm,h₃⟩

end HeunSpectralTrees.Periods
