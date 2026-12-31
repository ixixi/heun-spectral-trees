module

public import HeunSpectralTrees.Periods.SegmentLimit
public import HeunSpectralTrees.Main.UniformSegment

/-! # The Dirichlet law in order one, including the double root -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set Operator
open scoped Topology

theorem first_average (A : Operator 1) (s : List ℂ)
    (hs : (s : Multiset ℂ) = (A.Q 1).roots) :
    ∃ x y : ℂ, A.Q 1 = (X-C x)*(X-C y) ∧
      (uniformSegment x y : Measure ℂ) = dirichletAverage 1 s ∧
      (x = y → (uniformSegment x y : Measure ℂ) = Measure.dirac x) ∧
      Tendsto A.spectralMeasure atTop (𝓝 (uniformSegment x y)) ∧
      (uniformSegment x y : Measure ℂ).support = segment ℝ x y ∧
      Tendsto (fun i => hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ)
        (segment ℝ x y)) atTop (𝓝 0) := by
  obtain ⟨x,y,hQ,hw,hsu,hd⟩ := A.first_order
  have hp : (A.Q 1).rootSet ℂ = {x,y} := by
    ext z
    rw [mem_rootSet_of_ne A.monic.ne_zero,coe_aeval_eq_eval,hQ]
    simp [sub_eq_zero]
  obtain ⟨hμ,hh,hm⟩ := dirichlet_root_data A s hs
  rw [hp,convexHull_pair] at hh
  have hc : IsCompact (segment ℝ x y) := (segment_geometry x y).1
  have hA : CoefficientsTendsto (fun _ => A) A := fun _ _ _ _ => tendsto_const_nhds
  refine ⟨x,y,hQ,?_,?_,hw,hsu,hd⟩
  · apply unique_on_segment hsu.le hh.le
    exact cauchy_germ_of_moments (hsu.symm ▸ hc) (hh.symm ▸ hc)
      (fun m => (hA.limit_moments tendsto_id hw m).trans (hm m).symm)
  intro he
  exact collapsed_law _ _ (by rw [hsu,← he,segment_same])

end HeunSpectralTrees.Periods
