module

public import HeunSpectralTrees.Main.LevelDimension
public import HeunSpectralTrees.Main.HeightIdentity

/-! # Hausdorff dimension of the exceptional set of a finite envelope -/
@[expose] public noncomputable section
namespace HeunSpectralTrees
open Selection Geometry Filter Topology Set Polynomial MeasureTheory Asymptotics

variable {H : ℂ → ℝ} {x : ℂ} {n : ℕ} {F : Fin n → ℂ → ℝ}

theorem active_pair_of_nondifferentiable
    (hf : ∀ i, AnalyticAt ℝ (F i) x)
    (he : ∀ᶠ y in 𝓝 x, IsGreatest (range fun i => F i y) (H y))
    (hn : ¬ DifferentiableAt ℝ H x) :
    ∃ i j, F i x = H x ∧ F j x = H x ∧ fderiv ℝ (F i) x ≠ fderiv ℝ (F j) x := by
  obtain ⟨i,hi⟩ := he.self_of_nhds.1
  have hx : ContinuousAt H x := FiniteEnvelopeAt.continuousAt ⟨n,F,hf,he⟩
  by_contra hh
  refine hn ⟨fderiv ℝ (F i) x,hasFDerivAt_iff_isLittleO.mpr (isLittleO_iff.mpr ?_)⟩
  intro ε hε
  have h (j : Fin n) : ∀ᶠ y in 𝓝 x, F j y = H y →
      ‖H y - H x - fderiv ℝ (F i) x (y-x)‖ ≤ ε * ‖y-x‖ := by
    by_cases hj : F j x = H x
    · have hder : fderiv ℝ (F i) x = fderiv ℝ (F j) x :=
        by_contra fun ne => hh ⟨i,j,hi,hj,ne⟩
      have hl := hasFDerivAt_iff_isLittleO.mp (hf j).differentiableAt.hasFDerivAt
      filter_upwards [isLittleO_iff.mp hl hε] with y hy hyy
      rw [← hj,← hyy,hder]
      exact hy
    · filter_upwards [((hf j).continuousAt.sub hx).eventually_ne (sub_ne_zero.mpr hj)]
        with y hy hyy
      exact False.elim (hy (sub_eq_zero.mpr hyy))
  filter_upwards [he,eventually_all.mpr h] with y hy hy'
  obtain ⟨j,hj⟩ := hy.1
  exact hy' j hj

theorem singular_envelope_dimension (H : ℂ → ℝ) :
    dimH {x | FiniteEnvelopeAt H x ∧ ¬ DifferentiableAt ℝ H x} ≤ 1 := by
  by_contra! h
  obtain ⟨x,⟨⟨m,f,hf,he⟩,_⟩,hx⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  let S := fun i j => {z : ℂ | AnalyticAt ℝ (f i - f j) z ∧ (f i - f j) z = 0 ∧
    fderiv ℝ (f i - f j) z ≠ 0}
  have hb : dimH (⋃ i, ⋃ j, S i j) ≤ 1 := by
    simp only [dimH_iUnion,iSup_le_iff]
    exact fun i j => regular_level_dimension (f i - f j)
  apply (hx _ ?_).not_ge hb
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_all.mpr fun i => (hf i).eventually_analyticAt),
    mem_nhdsWithin_of_mem_nhds he.eventually_nhds] with y hy hyf hye
  obtain ⟨i,j,hi,hj,hne⟩ := active_pair_of_nondifferentiable hyf hye hy.2
  refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,(hyf i).sub (hyf j),?_,?_⟩⟩
  · exact sub_eq_zero.mpr (hi.trans hj.symm)
  rw [fderiv_sub (hyf i).differentiableAt (hyf j).differentiableAt]
  exact sub_ne_zero.mpr hne

theorem spectral_tree_dimension {k : ℕ} (A : Operator k)
    (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (ha : ∀ w ∈ spectralTree k (A.Q k), (A.Q k).eval w ≠ 0 →
      DistinctActiveAt (fun t => metricHeight k (A.Q k) t - heightConstant k) w) :
    dimH (spectralTree k (A.Q k)) ≤ 1 := by
  let F := fun t => metricHeight k (A.Q k) t - heightConstant k
  have h : spectralTree k (A.Q k) ⊆ ((A.Q k).roots.toFinset : Set ℂ) ∪
      {x | FiniteEnvelopeAt F x ∧ ¬DifferentiableAt ℝ F x} := by
    intro t ht
    rcases ht with ht|ht
    · exact Or.inl ht
    exact Or.inr ⟨(local_ray_formula A.pos).envelope A.pos A.degree_top A.monic hm ht.1,
      (ha t (Or.inr ht) ht.1).not_differentiable⟩
  refine (dimH_mono h).trans ?_
  rw [dimH_union,dimH_coe_finset]
  exact max_le (by simp) (singular_envelope_dimension F)

end HeunSpectralTrees
