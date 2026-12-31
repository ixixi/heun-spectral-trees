module

public import HeunSpectralTrees.Periods.LineDifference

/-! # Periods, distributions and the spectral limit on a line -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set Complex Selection
open scoped Topology

variable {k : ℕ}

theorem collapsed_law (μ : ProbabilityMeasure ℂ) (x : ℂ)
    (hs : (μ : Measure ℂ).support = {x}) : (μ : Measure ℂ) = Measure.dirac x := by
  have h : ∀ᵐ y ∂(μ : Measure ℂ), y = x := by
    rw [ae_iff]
    change (μ : Measure ℂ) ({x}ᶜ) = 0
    rw [← hs,Measure.measure_compl_support]
  ext s hs'
  rw [Measure.dirac_apply' _ hs']
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx,Pi.one_apply,← measure_univ (μ := (μ : Measure ℂ))]
    apply measure_congr
    filter_upwards [h] with y hy
    simp [hy,hx]
  · rw [indicator_of_notMem hx]
    exact measure_eq_zero_iff_ae_notMem.mpr (h.mono fun y hy => by simpa [hy] using hx)

theorem segment_limit (A : Operator k) (hk : 2 ≤ k)
    (hc : Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    (s : List ℂ) (hs : (s : Multiset ℂ) = (A.Q k).roots) :
    ∃ x ∈ (A.Q k).rootSet ℂ, ∃ y ∈ (A.Q k).rootSet ℂ,
      convexHull ℝ ((A.Q k).rootSet ℂ) = segment ℝ x y ∧
    ∃ μ : ProbabilityMeasure ℂ, (μ : Measure ℂ) = dirichletAverage k s ∧
      Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      Tendsto (fun i => hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ)
        (segment ℝ x y)) atTop (𝓝 0) ∧
      (μ : Measure ℂ).support = segment ℝ x y ∧
      (∀ ρ : Measure ℂ, IsFiniteMeasure ρ ∧ ρ.support ⊆ segment ℝ x y ∧
        solvesExterior k (A.Q k) ρ ↔ ρ = (μ : Measure ℂ)) ∧
      ((x = y ∧ (μ : Measure ℂ) = Measure.dirac x) ∨
       (x ≠ y ∧ NullSingletonClass (μ : Measure ℂ) ∧
        let b := (y-x)/I
        ∀ t ∈ segment ℝ x y, (A.Q k).eval t ≠ 0 →
          ∃ r > 0, ∃ L R : ℂ → ℂ,
            AnalyticOnNhd ℂ L (ball t r) ∧ AnalyticOnNhd ℂ R (ball t r) ∧
            (∀ z ∈ ball t r, pfOperator k (A.Q k) L z = -1/((k:ℂ)-1) ∧
              pfOperator k (A.Q k) R z = -1/((k:ℂ)-1) ∧ pfOperator k (A.Q k) (L-R) z = 0) ∧
            (∀ z ∈ ball t r, ((z-t)/b).re < 0 → cauchy μ z = L z) ∧
            (∀ z ∈ ball t r, 0 < ((z-t)/b).re → cauchy μ z = R z) ∧
            (∀ q : ℂ → ℝ, HasCompactSupport q → ContDiff ℝ 1 q → tsupport q ⊆ ball t r →
              ((2*Real.pi * (∫ u, q u ∂(μ : Measure ℂ)) : ℝ) : ℂ) =
                ∫ v : ℝ, let z := t+(v:ℂ)*I*b; b*(R z-L z)*(q z:ℂ)) ∧
            AnalyticAt ℂ (segmentAction A t b) t ∧
            ∀ᶠ z in 𝓝 t,
              HasDerivAt (segmentAction A t b) (-(L z-R z)) z ∧
              (L z - R z = ∫ v, sideEta A (t+b) z v - sideEta A (t-b) z v ∂pathMeasure) ∧
              segmentAction A t b z =
                (∫ v, sideOmega A (t+b) z v - sideOmega A (t-b) z v ∂pathMeasure) -
                  (slitLog (t-(t+b)) (z-(t+b)) - slitLog (t-(t-b)) (z-(t-b))))) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := A.leading_hull_segment hc
  obtain ⟨μ,hμ,hw,hd⟩ := dirichlet_segment A hk hc s hs
  obtain ⟨ν,hν,huni⟩ := collinear_exterior_characterization A hk hc
  have : ν = μ := tendsto_nhds_unique hν hw
  subst ν
  rw [hxy] at hd huni
  have hu : (μ : Measure ℂ).support = segment ℝ x y := by
    rw [hμ,(dirichlet_root_data A s hs).2.1,hxy]
  refine ⟨x,hx,y,hy,hxy,μ,hμ,hw,hd,hu,huni,?_⟩
  by_cases he : x = y
  · left
    refine ⟨he,collapsed_law μ x ?_⟩
    rwa [← he,segment_same] at hu
  obtain ⟨ν,hν,hno,_,hj⟩ := segment_jump A hk hc hx hy he hxy
  have : ν = μ := tendsto_nhds_unique hν hw
  subst ν
  refine Or.inr ⟨he,hno,?_⟩
  intro b
  change ∀ t ∈ segment ℝ x y, _ at hj
  intro t ht hnt
  obtain ⟨r,hr,L,R,hL,hR,hpf,hl,hu',htest⟩ := hj t ht hnt
  have hb : b ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm he)) I_ne_zero
  have hv : y-x = I*b := (mul_div_cancel₀ _ I_ne_zero).symm
  exact ⟨r,hr,L,R,hL,hR,hpf,hl,hu',htest,
    line_difference A hnt ht hb hv hw hxy hu hr hL hR hl hu'⟩

end HeunSpectralTrees.Periods
