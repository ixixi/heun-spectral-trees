module

public import HeunSpectralTrees.Periods.SectorChange
public import HeunSpectralTrees.Periods.MassPeriod
public import HeunSpectralTrees.Main.Convergence
public import HeunSpectralTrees.Selection.ChartUnique

@[expose] public section

/-! # Variation of Stieltjes fractions for the actual spectral limit -/

noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Geometry MeasureTheory Selection Planar
open scoped Topology Real

variable {k : ℕ} (A : Operator k) {z : ℝ → ℂ} {u : ℝ}
    {γ δ : ℝ → ℝ → ℂ}

theorem selected_variation (hk : 1 < k)
    (hn : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    (hz : AnalyticAt ℝ z u)
    (hp : ∀ᶠ x in 𝓝 u, OrientedPair k (A.Q k) (z x) (deriv z x) (γ x) (δ x)) :
    ∃ μ : ProbabilityMeasure ℂ, Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      ∃ U ∈ 𝓝 u, ∃ σ : ℝ → ProbabilityMeasure ℂ,
        (∀ x ∈ U, IsCompact (σ x : Measure ℂ).support ∧
          (∀ᵐ w ∂volume, cauchy (σ x) w ^ k = (w-z x)/(A.Q k).eval w) ∧
          (∀ ν : ProbabilityMeasure ℂ, IsCompact (ν : Measure ℂ).support →
            (∀ᵐ w ∂volume, cauchy ν w ^ k = (w-z x)/(A.Q k).eval w) → ν = σ x) ∧
          sectorFraction (γ x) (δ x) (σ x) = sectorAngle (γ x) (δ x) / (2*π) ∧
          ∀ᶠ s in atTop, (∃ Z, SectorCycle k (A.Q k) (z x) (γ x) (δ x) Z s) ∧
            ∀ Z, SectorCycle k (A.Q k) (z x) (γ x) (δ x) Z s →
              (sectorFraction (γ x) (δ x) (σ x) : ℂ) =
                sectorIntegral k (A.Q k) (z x) (γ x) (δ x) Z s / (2*π*Complex.I)) ∧
        ∀ a b, a < b → Icc a b ⊆ U →
          (μ : Measure ℂ).real (z '' Icc a b) =
            sectorFraction (γ b) (δ b) (σ b) - sectorFraction (γ a) (δ a) (σ a) ∧
          sectorFraction (γ a) (δ a) (σ a) < sectorFraction (γ b) (δ b) (σ b) := by
  obtain ⟨μ,hw,_,he,_,_,_,hs,_,hK,_,_,ha,_⟩ := spectral_selection A hk hn
  have hm := Geometry.multiplicity_lt_order A.degree_top hn
  obtain ⟨U,hU,hf⟩ := sector_variation hz A.pos A.degree_top A.monic hm hp hK
    (EventuallyEq.of_eq he)
  obtain ⟨V,hV,hg⟩ := eventually_iff_exists_mem.mp hp
  have haux (x : ℝ) : ∃ ν : ProbabilityMeasure ℂ, x ∈ V →
      IsCompact (ν : Measure ℂ).support ∧
        (∀ᵐ w ∂volume, cauchy ν w ^ k = (w-z x)/(A.Q k).eval w) := by
    by_cases hx : x ∈ V
    · have h := hg x hx
      have ht : z x ∈ (μ : Measure ℂ).support := by
        rw [hs]
        exact Or.inr ⟨h.regular,_,_,h.left,h.right,h.ne⟩
      obtain ⟨ν,hν,hν'⟩ := ha.2.2 _ ht h.regular
      exact ⟨ν,fun _ => ⟨hν,hν'⟩⟩
    · exact ⟨μ,fun h => (hx h).elim⟩
  choose σ hσ using haux
  refine ⟨μ,hw,U ∩ V,inter_mem hU hV,σ,?_,?_⟩
  · intro x hx
    obtain ⟨hc,hq⟩ := hσ x hx.2
    have h := hg x hx.2
    exact ⟨hc,hq,fun _ h₁ h₂ => auxiliary_unique A.pos A.degree_top A.monic hm h₁ h₂ hc hq,
      (mass_period h.left h.right h.ne A.pos A.degree_top A.monic hm h.regular hc hq).2⟩
  intro a b hab ha
  obtain ⟨hc,hq⟩ := hσ a (ha (left_mem_Icc.mpr hab.le)).2
  obtain ⟨hc',hq'⟩ := hσ b (ha (right_mem_Icc.mpr hab.le)).2
  exact hf a b hab (fun x hx => (ha hx).1) _ _ hc hq hc' hq'

end HeunSpectralTrees.Periods
