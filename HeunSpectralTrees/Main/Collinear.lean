module

public import HeunSpectralTrees.Main.Averaged
public import HeunSpectralTrees.Periods.Identify

/-! # Weak convergence for collinear leading roots -/
@[expose] public noncomputable section

namespace HeunSpectralTrees

open Polynomial Filter Topology MeasureTheory Metric

theorem finite_collinear_segment (s : Set ℂ) (hf : s.Finite) (hn : s.Nonempty)
    (hc : Collinear ℝ s) :
    ∃ a ∈ s, ∃ b ∈ s, convexHull ℝ s = segment ℝ a b := by
  obtain ⟨p,v,hs⟩ := (collinear_iff_exists_forall_eq_smul_vadd s).mp hc
  let L : ℝ →ᵃ[ℝ] ℂ := ⟨fun x => x • v + p, LinearMap.id.smulRight v, by
    intro x y
    simp [add_smul, add_assoc]⟩
  let _ := hf.fintype
  let _ : Nonempty s := hn.to_subtype
  choose r hr using fun x : s => hs x.val x.property
  have he (x : s) : L (r x) = x.val := (hr x).symm
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  refine ⟨a,a.property,b,b.property,Set.Subset.antisymm ?_
    ((convex_convexHull ℝ s).segment_subset (subset_convexHull _ _ a.property)
      (subset_convexHull _ _ b.property))⟩
  apply convexHull_min _ (convex_segment _ _)
  intro x hx
  rw [← he a, ← he b, ← image_segment]
  exact ⟨r ⟨x,hx⟩, Icc_subset_segment ⟨ha _ (Finset.mem_univ _), hb _ (Finset.mem_univ _)⟩,
    he ⟨x,hx⟩⟩

namespace Operator

variable {k : ℕ} (A : Operator k)

theorem leading_hull_segment (hc : Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ)) :
    ∃ a ∈ (A.Q k).rootSet ℂ, ∃ b ∈ (A.Q k).rootSet ℂ,
      convexHull ℝ ((A.Q k).rootSet ℂ) = segment ℝ a b := by
  have he : (A.Q k).rootSet ℂ = ((A.Q k).roots.toFinset : Set ℂ) := by
    ext z
    rw [mem_rootSet_of_ne A.monic.ne_zero, coe_aeval_eq_eval, Finset.mem_coe,
      Multiset.mem_toFinset, mem_roots A.monic.ne_zero, Polynomial.IsRoot.def]
  have hd : 0 < (A.Q k).degree := by rw [← natDegree_pos_iff_degree_pos,A.degree_top]; omega
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (A.Q k) hd.ne'
  refine finite_collinear_segment _ ((A.Q k).rootSet_finite ℂ) ⟨x,?_⟩ (he ▸ hc)
  rw [mem_rootSet_of_ne A.monic.ne_zero, coe_aeval_eq_eval]
  exact hx

/-- No regularity of a limiting distribution or simplicity of the roots is assumed. -/
theorem collinear_limit (hk : 1 < k)
    (hc : Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ)) :
    ∃ μ : ProbabilityMeasure ℂ, Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      (μ : Measure ℂ).support ⊆ convexHull ℝ ((A.Q k).rootSet ℂ) ∧
      ∀ m : ℕ, (∫ z, z ^ m ∂(μ : Measure ℂ)) = A.moment m := by
  obtain ⟨a,_,b,_,hab⟩ := A.leading_hull_segment hc
  have ha : CoefficientsTendsto (fun _ => A) A := fun _ _ _ _ => tendsto_const_nhds
  obtain ⟨φ,μ,hφ,hμ,hcμ,hsμ⟩ := ha.admissible_subsequence hk tendsto_id
  have hm := ha.limit_moments hφ.tendsto_atTop hμ
  refine ⟨μ,?_,hsμ,hm⟩
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨θ,ν,hθ,hν,hcν,hsν⟩ := ha.admissible_subsequence hk hψ
  have hn := ha.limit_moments (hψ.comp hθ.tendsto_atTop) hν
  rw [hab] at hsμ hsν
  have hg := cauchy_germ_of_moments hcμ.2.1 hcν.2.1
    (fun m => (hm m).trans (hn m).symm)
  have heq : (μ : Measure ℂ) = (ν : Measure ℂ) := Periods.unique_on_segment hsμ hsν hg
  have he : μ = ν := Subtype.ext heq
  rw [he]
  exact ⟨θ,hν⟩

theorem collinear_identification (hk : 1 < k)
    (hc : Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    {ν : ProbabilityMeasure ℂ}
    (hs : (ν : Measure ℂ).support ⊆ convexHull ℝ ((A.Q k).rootSet ℂ))
    (hm : ∀ m : ℕ, (∫ z, z ^ m ∂(ν : Measure ℂ)) = A.moment m) :
    Tendsto A.spectralMeasure atTop (𝓝 ν) := by
  obtain ⟨a,_,b,_,hab⟩ := A.leading_hull_segment hc
  obtain ⟨μ,hμ,hsμ,hμm⟩ := A.collinear_limit hk hc
  rw [hab] at hsμ hs
  have h := (Periods.segment_geometry a b).1
  have hg := cauchy_germ_of_moments (h.of_isClosed_subset Measure.isClosed_support hsμ)
    (h.of_isClosed_subset Measure.isClosed_support hs)
    (fun m => (hμm m).trans (hm m).symm)
  have heq : (μ : Measure ℂ) = (ν : Measure ℂ) := Periods.unique_on_segment hsμ hs hg
  have he : μ = ν := Subtype.ext heq
  exact he ▸ hμ

end Operator
end HeunSpectralTrees
