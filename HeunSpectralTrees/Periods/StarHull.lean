module

public import HeunSpectralTrees.Periods.StarMoment
public import HeunSpectralTrees.Periods.Plane

/-! # Distinct positive solutions of the exterior equation in the same hull -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Geometry Polynomial MeasureTheory Filter Set Bornology
open scoped Topology Real ComplexConjugate

variable {k : ℕ} (A : Operator k)

theorem star_noncollinear (hk : 3 ≤ k) (hQ : A.Q k = X^(k+1)-X) :
    ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ) := by
  have hk' : 0 < k := by omega
  let b := Complex.exp (2*π*Complex.I/k)
  have hp : IsPrimitiveRoot b k := Complex.isPrimitiveRoot_exp _ hk'.ne'
  have hr (z : ℂ) (hz : z = 0 ∨ z^k = 1) :
      z ∈ ((A.Q k).roots.toFinset : Set ℂ) := by
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots A.monic.ne_zero,Polynomial.IsRoot.def,
      arm_eval hQ]
    rcases hz with h|h <;> simp [h]
  intro hc
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem (hr 0 (.inl rfl))).mp hc
  obtain ⟨r,hr1⟩ := hv 1 (hr 1 (.inr (one_pow k)))
  obtain ⟨s,hs⟩ := hv b (hr b (.inr hp.pow_eq_one))
  simp only [vadd_eq_add,add_zero,Complex.real_smul] at hr1 hs
  have hn : r ≠ 0 := by intro h; simp [h] at hr1
  have hv' : v.im = 0 := by
    have hi := congrArg Complex.im hr1
    simpa [Complex.mul_im,hn] using hi.symm
  have hreal : conj b = b := by rw [Complex.conj_eq_iff_im,hs]; simp [hv']
  have h2 : b^2 = 1 := by
    have h := unit_conj (Complex.norm_eq_one_of_pow_eq_one hp.pow_eq_one hk'.ne')
    rw [pow_two]
    rwa [hreal] at h
  have hd := Nat.le_of_dvd (by decide : 0 < 2) ((hp.pow_eq_one_iff_dvd 2).mp h2)
  omega

theorem star_in_hull (hQ : A.Q k = X^(k+1)-X) :
    radialStar k ⊆ convexHull ℝ ((A.Q k).rootSet ℂ) := by
  rintro z ⟨ζ,hζ,h⟩
  refine (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_) h
  all_goals rw [mem_rootSet_of_ne A.monic.ne_zero,coe_aeval_eq_eval,arm_eval hQ]
  all_goals simp [hζ]

theorem star_area_zero (hk : 0 < k) : volume (radialStar k) = 0 := by
  have e : radialStar k = ⋃ ζ ∈ (rootDirections k : Set ℂ), segment ℝ 0 ζ := by
    ext z
    simp [radialStar,direction_mem hk]
  rw [e,measure_biUnion_null_iff (rootDirections k).countable_toSet]
  exact fun _ _ => segment_area_zero _ _

theorem star_distinct_solutions (hk : 3 ≤ k) (hQ : A.Q k = X^(k+1)-X) :
    IsProbabilityMeasure (starLaw k) ∧ (starLaw k).support ⊆ convexHull ℝ ((A.Q k).rootSet ℂ) ∧
    solvesExterior k (A.Q k) (starLaw k) ∧
    ∃ ν : ProbabilityMeasure ℂ, (ν : Measure ℂ) ≠ starLaw k ∧
      (ν : Measure ℂ).support = convexHull ℝ ((A.Q k).rootSet ℂ) ∧
      (ν : Measure ℂ) ≪ volume ∧ solvesExterior k (A.Q k) ν ∧
      ∀ᶠ z in cobounded ℂ, Selection.cauchy ν z = Selection.cauchy (starLaw k) z := by
  have hk' : 2 ≤ k := by omega
  have := star_probability hk'
  have he := starLaw_solves A hk' hQ
  obtain ⟨ν,ht,ha,he',_⟩ := dirichlet_planar_solution A hk' (star_noncollinear A hk hQ)
  have hv : IsCompact (ν : Measure ℂ).support :=
    ht ▸ ((A.Q k).rootSet_finite ℂ).isCompact_convexHull ℝ
  have hs : IsCompact (starLaw k).support := (star_support hk').symm ▸ star_compact hk'
  refine ⟨inferInstance,(star_support hk').le.trans (star_in_hull A hQ),he,ν,?_,ht,ha,he',
    cauchy_exterior_eq hk' A.degree_top A.monic hv hs he' he⟩
  intro h
  have h0 : (starLaw k) (starLaw k).support = 0 := by
    rw [star_support hk',← h]
    exact ha (star_area_zero A.pos)
  have hz : (starLaw k) univ = 0 := by
    rw [← union_compl_self (starLaw k).support]
    exact measure_union_null h0 (starLaw k).measure_compl_support
  exact one_ne_zero (by rwa [measure_univ] at hz)

end HeunSpectralTrees.Periods
