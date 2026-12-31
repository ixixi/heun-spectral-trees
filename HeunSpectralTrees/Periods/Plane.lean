module

public import HeunSpectralTrees.Periods.LineNull
public import HeunSpectralTrees.Periods.Triangle

/-!
# Dirichlet averages of noncollinear points have an area density

If the first two roots are distinct, condition on every variable except
the first two beta splits. The remaining average lies off their common
line almost surely. A repeated initial root is treated by induction.
-/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory Polynomial ProbabilityTheory Filter Set Bornology
open scoped Topology Real

variable {k : ℕ}

theorem average_planar_absolute (hk : 0 < k) (s : List ℂ)
    (hn : ¬ Collinear ℝ {z | z ∈ s}) :
    dirichletAverage k s ≪ volume := by
  induction s with
  | nil => exact (hn (by simp [collinear_empty])).elim
  | cons ξ s ih =>
    cases s with
    | nil => exact (hn (by simp [collinear_singleton])).elim
    | cons η s =>
      have ha : 0 < (k:ℝ)⁻¹ := by positivity
      have hb : 0 < ((η::s).length:ℝ) * (k:ℝ)⁻¹ := by
        rw [List.length_cons]; positivity
      rw [dirichletAverage,ite_eq_right (List.cons_ne_nil _ _)]
      by_cases hξη : ξ = η
      · subst ξ
        have he : {z | z ∈ η::η::s} = {z | z ∈ η::s} := by
          ext z
          simp
        rw [he] at hn
        have := (dirichlet_data hk (η::s) (List.cons_ne_nil _ _)).1
        exact blend_absolute ha hb (ih hn) η
      · obtain ⟨L,hL,hz⟩ := affine_marks hξη hn
        have hs : s ≠ [] := by intro h; simp [h] at hz
        have hl := List.length_pos_iff.mpr hs
        have := (dirichlet_data hk s hs).1
        rw [dirichletAverage,ite_eq_right hs]
        exact two_splits_absolute ha hb ha (by positivity) hξη L hL
          (average_level_null hk L (L η) s hz)

theorem dirichlet_planar_solution (A : Operator k) (hk : 2 ≤ k)
    (hc : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ)) :
    ∃ ν : ProbabilityMeasure ℂ, (ν : Measure ℂ).support = convexHull ℝ ((A.Q k).rootSet ℂ) ∧
      (ν : Measure ℂ) ≪ volume ∧ solvesExterior k (A.Q k) ν ∧
      ∀ m : ℕ, (∫ z, z^m ∂(ν : Measure ℂ)) = A.moment m := by
  let s := (A.Q k).roots.toList
  have hs : (s : Multiset ℂ) = (A.Q k).roots := Multiset.coe_toList _
  obtain ⟨hp,ht,hm⟩ := dirichlet_root_data A s hs
  have he : {z | z ∈ s} = ((A.Q k).roots.toFinset : Set ℂ) := by
    ext z
    simp only [mem_ofPred_eq, ← Multiset.mem_coe, hs, Finset.mem_coe, Multiset.mem_toFinset]
  refine ⟨⟨_,hp⟩,ht,average_planar_absolute A.pos s ?_,dirichlet_exterior A hk s hs,hm⟩
  rwa [he]

theorem second_solution_of_null_support (A : Operator k) (hk : 2 ≤ k)
    (hc : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    {μ : ProbabilityMeasure ℂ} (hw : Tendsto A.spectralMeasure atTop (𝓝 μ))
    (hz : volume (μ : Measure ℂ).support = 0) :
    ∃ ν : ProbabilityMeasure ℂ, ν ≠ μ ∧
      (ν : Measure ℂ).support = convexHull ℝ ((A.Q k).rootSet ℂ) ∧ (ν : Measure ℂ) ≪ volume ∧
      solvesExterior k (A.Q k) ν ∧
      ∀ᶠ z in cobounded ℂ, Selection.cauchy ν z = Selection.cauchy μ z := by
  obtain ⟨ν,ht,ha,he,_⟩ := dirichlet_planar_solution A hk hc
  have hv : Operator.CoefficientsTendsto (fun _ => A) A := fun _ _ _ _ => tendsto_const_nhds
  have hm := (hv.admissible_limit hk tendsto_id hw).1.2.1
  have hn : IsCompact (ν : Measure ℂ).support :=
    ht ▸ ((A.Q k).rootSet_finite ℂ).isCompact_convexHull ℝ
  refine ⟨ν,?_,ht,ha,he,cauchy_exterior_eq hk A.degree_top A.monic hn hm he
    (weak_limit_solves A hk hw)⟩
  rintro rfl
  have h := ha hz
  have h' := (ν : Measure ℂ).measure_compl_support
  have hz' : (ν : Measure ℂ) univ = 0 := by
    rw [← union_compl_self (ν : Measure ℂ).support]
    exact measure_union_null h h'
  exact one_ne_zero (by rwa [measure_univ] at hz')

end HeunSpectralTrees.Periods
