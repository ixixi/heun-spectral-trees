module

public import HeunSpectralTrees.Main.Joint
public import HeunSpectralTrees.Selection.ChartAdmission

/-! # The support test implies a tie at every ordinary parameter -/
@[expose] public noncomputable section
namespace HeunSpectralTrees
open Geometry Selection Periods Polynomial MeasureTheory

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ}

theorem auxiliary_implies_tie (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0)
    (ha : admitsAuxiliary k Q t) : IsTie k Q t := by
  obtain ⟨σ,hs,he⟩ := ha
  exact tie_of_auxiliary (μ:=σ) hk hd hQ hm ht hs he

theorem oneRay_exclusion (hk : 0 < k) (x : JointPoint k) (hx : x ∈ oneRayDomain k) :
    ¬ admitsAuxiliary k (monicPolynomial x.1) x.2 :=
  fun ha => hx.2.2 (auxiliary_implies_tie hk (monicPolynomial_degree x.1)
    (monicPolynomial_monic x.1) hx.1 hx.2.1 ha)

theorem locus_subset_tree_of_monic (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) :
    auxiliaryLocus k Q ⊆ spectralTree k Q := by
  intro w hw
  by_cases h : Q.eval w = 0
  · exact Or.inl (Multiset.mem_toFinset.mpr ((mem_roots hQ.ne_zero).mpr h))
  exact Or.inr ⟨h,auxiliary_implies_tie hk hd hQ hm h (Or.resolve_left hw h)⟩

theorem locus_subset_tree (A : Operator k) (hm : ∀ z, (A.Q k).rootMultiplicity z < k) :
    auxiliaryLocus k (A.Q k) ⊆ spectralTree k (A.Q k) :=
  locus_subset_tree_of_monic A.pos A.degree_top A.monic hm

end HeunSpectralTrees
