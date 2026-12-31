module

public import HeunSpectralTrees.Periods.LineJump
public import HeunSpectralTrees.Periods.LineNull

/-! # The collinear jump theorem for the spectral limit -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Selection Set Metric Complex
open scoped Topology

variable {k : ℕ} {x y : ℂ}

theorem average_no_atoms (hk : 0 < k) {s : List ℂ} (hx : x ∈ s) (hy : y ∈ s)
    (hne : x ≠ y) : NullSingletonClass (dirichletAverage k s) := by
  have hu : ∃ L : ℂ →L[ℝ] ℝ, L x ≠ L y := by
    by_cases h : x.re = y.re
    · exact ⟨imCLM,fun e => hne (Complex.ext h e)⟩
    · exact ⟨reCLM,h⟩
  obtain ⟨L,hL⟩ := hu
  refine ⟨fun z => measure_eq_zero_iff_ae_notMem.mpr ?_⟩
  have h : ∃ w ∈ s, L w ≠ L z := by
    by_cases hz : L x = L z
    · exact ⟨y,hy,fun e => hL (hz.trans e.symm)⟩
    · exact ⟨x,hx,hz⟩
  filter_upwards [average_level_null hk L (L z) s h] with w hw hw'
  exact hw (congrArg L (mem_singleton_iff.mp hw'))

theorem segment_jump (A : Operator k) (hk : 2 ≤ k)
    (hc : Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    (hx : x ∈ (A.Q k).rootSet ℂ) (hy : y ∈ (A.Q k).rootSet ℂ) (hne : x ≠ y)
    (hxy : convexHull ℝ ((A.Q k).rootSet ℂ) = segment ℝ x y) :
    let b := (y-x)/I
    ∃ μ : ProbabilityMeasure ℂ, Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      NullSingletonClass (μ : Measure ℂ) ∧ (μ : Measure ℂ).support = segment ℝ x y ∧
      ∀ t ∈ segment ℝ x y, (A.Q k).eval t ≠ 0 →
        ∃ r > 0, ∃ L R : ℂ → ℂ,
          AnalyticOnNhd ℂ L (ball t r) ∧ AnalyticOnNhd ℂ R (ball t r) ∧
          (∀ z ∈ ball t r, pfOperator k (A.Q k) L z = -1/((k:ℂ)-1) ∧
            pfOperator k (A.Q k) R z = -1/((k:ℂ)-1) ∧ pfOperator k (A.Q k) (L-R) z = 0) ∧
          (∀ z ∈ ball t r, ((z-t)/b).re < 0 → cauchy μ z = L z) ∧
          (∀ z ∈ ball t r, 0 < ((z-t)/b).re → cauchy μ z = R z) ∧
          ∀ q : ℂ → ℝ, HasCompactSupport q → ContDiff ℝ 1 q → tsupport q ⊆ ball t r →
            ((2*Real.pi * (∫ u, q u ∂(μ : Measure ℂ)) : ℝ) : ℂ) =
              ∫ v : ℝ, let z := t+(v:ℂ)*I*b; b*(R z-L z)*(q z:ℂ) := by
  let b := (y-x)/I
  have hb : b ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne.symm) I_ne_zero
  have hv : y-x = I*b := (mul_div_cancel₀ _ I_ne_zero).symm
  let s := (A.Q k).roots.toList
  have hs : (s : Multiset ℂ) = (A.Q k).roots := Multiset.coe_toList _
  have hroot (u : ℂ) (hu : u ∈ (A.Q k).rootSet ℂ) : u ∈ s := by
    rw [← Multiset.mem_coe,hs,mem_roots A.monic.ne_zero,Polynomial.IsRoot.def]
    rwa [mem_rootSet_of_ne A.monic.ne_zero,coe_aeval_eq_eval] at hu
  obtain ⟨μ,hμ,hw,_⟩ := dirichlet_segment A hk hc s hs
  have hu : (μ : Measure ℂ).support = segment ℝ x y := by
    rw [hμ,(dirichlet_root_data A s hs).2.1,hxy]
  have he := weak_limit_solves A hk hw
  refine ⟨μ,hw,by rw [hμ]; exact average_no_atoms A.pos (hroot _ hx) (hroot _ hy) hne,hu,?_⟩
  intro t ht ht'
  obtain ⟨r,hr,L,R,ha,hb',h₁,hL,hR⟩ := line_branches hk ht' hu.le he ht hb hv
  have hcom : IsCompact (μ : Measure ℂ).support := by rw [hu]; exact (segment_geometry _ _).1
  exact ⟨r,hr,L,R,ha,hb',h₁,hL,hR,fun _ => line_jump hcom hb ha hb' hL hR⟩

end HeunSpectralTrees.Periods
