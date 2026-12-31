module

public import HeunSpectralTrees.Periods.ExteriorPF
public import HeunSpectralTrees.Periods.Identify
public import HeunSpectralTrees.Main.Hull

/-!
# The exterior equation of a spectral limit

All subsequential limits, including along varying operators, satisfy both
conditions of Problem 3. The nonseparation and area assertions in the
conditional uniqueness statement concern the whole auxiliary locus.
The segment version has no geometric input beyond collinearity.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology Real

variable {k : ℕ} (A : Operator k) {μ : ProbabilityMeasure ℂ}

theorem solves_of_moments (hk : 2 ≤ k) {ρ : Measure ℂ} [IsFiniteMeasure ρ]
    (hc : IsCompact ρ.support) (hm : ∀ m : ℕ, (∫ x, x^m ∂ρ) = A.moment m) :
    solvesExterior k (A.Q k) ρ := by
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  apply pf_of_radial A hk
  filter_upwards [tendsto_norm_cobounded_atTop.eventually
    (eventually_gt_atTop (max 1 R))] with z hz
  have hs := cauchy_series (μ := ρ) (lt_max_of_lt_left zero_lt_one)
    (fun x hx => (hR x hx).trans (le_max_right 1 R)) hz
  simp_rw [hm] at hs
  exact hs

theorem weak_limit_solves (hk : 2 ≤ k) (h : Tendsto A.spectralMeasure atTop (𝓝 μ)) :
    solvesExterior k (A.Q k) μ :=
  pf_of_radial A hk _ (A.limit_cauchy h)

theorem weak_limit_quartic (B : Operator 3) (h : Tendsto B.spectralMeasure atTop (𝓝 μ)) :
    let F := Selection.cauchy μ
    let Q := B.Q 3
    ∀ᶠ t in cobounded ℂ,
      81 * Q.eval t * iteratedDeriv 3 F t +
      162 * Q.derivative.eval t * iteratedDeriv 2 F t +
      90 * Q.derivative.derivative.eval t * deriv F t +
      10 * Q.derivative.derivative.derivative.eval t * F t + 30 = 0 :=
  (solvesExterior_three _ _).mp (weak_limit_solves B (by decide) h)

theorem varying_limit_solves (hk : 2 ≤ k) {B : ℕ → Operator k} {N : ℕ → ℕ}
    (hB : Operator.CoefficientsTendsto B A) (hN : Tendsto N atTop atTop)
    (h : Tendsto (fun i => (B i).spectralMeasure (N i)) atTop (𝓝 μ)) :
    admissible k (A.Q k) μ ∧ solvesExterior k (A.Q k) μ := by
  have ha := (hB.admissible_limit hk hN h).1
  exact ⟨ha,solves_of_moments A hk ha.2.1 (hB.limit_moments hN h)⟩

theorem exists_admissible_solution (hk : 2 ≤ k) :
    ∃ ν : ProbabilityMeasure ℂ, admissible k (A.Q k) ν ∧ solvesExterior k (A.Q k) ν := by
  have ha : Operator.CoefficientsTendsto (fun _ => A) A :=
    fun _ _ _ _ => tendsto_const_nhds
  obtain ⟨φ,ν,hφ,hν,_⟩ := ha.admissible_subsequence hk tendsto_id
  exact ⟨ν,varying_limit_solves A hk ha hφ.tendsto_atTop hν⟩

theorem uniqueness_of_locus_geometry (hk : 2 ≤ k)
    (ht : IsCompact (auxiliaryLocus k (A.Q k)))
    (hc : IsPreconnected (auxiliaryLocus k (A.Q k))ᶜ)
    (hz : volume (auxiliaryLocus k (A.Q k)) = 0) :
    ∃ μ : ProbabilityMeasure ℂ,
      (∀ ρ : Measure ℂ, admissible k (A.Q k) ρ ∧ solvesExterior k (A.Q k) ρ ↔
        ρ = (μ : Measure ℂ)) ∧
      ∀ B : ℕ → Operator k, Operator.CoefficientsTendsto B A →
        ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
        Tendsto (fun i => (B i).spectralMeasure (N i)) atTop (𝓝 μ) := by
  obtain ⟨ν,ha,he⟩ := exists_admissible_solution A hk
  have hu (ρ : Measure ℂ) :
      admissible k (A.Q k) ρ ∧ solvesExterior k (A.Q k) ρ ↔ ρ = (ν : Measure ℂ) := by
    constructor
    · rintro ⟨ha',he'⟩
      exact unique_on_auxiliary_locus hk A.degree_top A.monic ht hc hz ha' ha he' he
    · rintro rfl
      exact ⟨ha,he⟩
  refine ⟨ν,hu,?_⟩
  intro B hB N hN
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  have hs : Operator.CoefficientsTendsto (B ∘ φ) A :=
    fun j hj l hl => (hB j hj l hl).comp hφ
  obtain ⟨θ,ρ,hθ,hρ,haρ,_⟩ := hs.admissible_subsequence hk (hN.comp hφ)
  have hs' : Operator.CoefficientsTendsto ((B ∘ φ) ∘ θ) A :=
    fun j hj l hl => (hs j hj l hl).comp hθ.tendsto_atTop
  have heρ := varying_limit_solves A hk hs' ((hN.comp hφ).comp hθ.tendsto_atTop) hρ
  have hEq : ρ = ν := Subtype.ext ((hu ρ).mp heρ)
  rw [← hEq]
  exact ⟨θ,hρ⟩

theorem collinear_exterior_characterization (hk : 2 ≤ k)
    (hc : Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ)) :
    ∃ ν : ProbabilityMeasure ℂ, Tendsto A.spectralMeasure atTop (𝓝 ν) ∧
      ∀ ρ : Measure ℂ, IsFiniteMeasure ρ ∧
        ρ.support ⊆ convexHull ℝ ((A.Q k).rootSet ℂ) ∧ solvesExterior k (A.Q k) ρ ↔
        ρ = (ν : Measure ℂ) := by
  obtain ⟨a,_,b,_,hab⟩ := A.leading_hull_segment hc
  obtain ⟨ν,hw,hs,_⟩ := A.collinear_limit hk hc
  have he := weak_limit_solves A hk hw
  refine ⟨ν,hw,?_⟩
  intro ρ
  constructor
  · rintro ⟨hf,hs',he'⟩
    rw [hab] at hs hs'
    exact unique_exterior_on_segment hk A.degree_top A.monic hs' hs he' he
  · rintro rfl
    exact ⟨inferInstance,hs,he⟩

end HeunSpectralTrees.Periods
