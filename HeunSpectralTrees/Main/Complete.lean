module

public import HeunSpectralTrees.Main.Quartic
public import HeunSpectralTrees.Main.UniformDet
public import HeunSpectralTrees.Periods.StarRays

@[expose] public section

/-! # The valence of the central vertex and joint convergence for all lower coefficients -/

noncomputable section
namespace HeunSpectralTrees
open Geometry Selection Periods Polynomial MeasureTheory Filter Topology Planar
variable {k : ℕ} (A : Operator k)

theorem central_degree (hk : 3 ≤ k) (hQ : A.Q k = X^(k+1)-X) :
    ∃ μ : ProbabilityMeasure ℂ, ∃ V : Set ℂ,
    EmbeddedTree k (A.Q k) μ V ∧ Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
    ∃ v : V, v.val = 0 ∧ Nat.card ((embeddedGraph k (A.Q k) μ V).neighborSet v) = k := by
  obtain ⟨μ,V,h,hμ,_⟩ := spectral_tree A hk (star_noncollinear A hk hQ)
  have hz : 0 ∈ V := h.roots (Multiset.mem_toFinset.mpr ((mem_roots A.monic.ne_zero).mpr
    (by rw [IsRoot.def,arm_eval hQ,zero_mul])))
  exact ⟨μ,V,h,hμ,⟨0,hz⟩,rfl,(h.degree ⟨0,hz⟩).trans
    (star_central_count (by omega) A.degree_top hQ A.monic)⟩

theorem uniform_all_lower (hk : 1 < k) :
    TendstoLocallyUniformlyOn (normalizedDet A) centeredHeight atTop (oneRayDomain k) := by
  let Q : ℂ[X] := X^(k+1)-X
  have hdeg : Q.natDegree = k+1 := by
    rw [show Q = X^(k+1)-X from rfl,natDegree_sub_eq_left_of_natDegree_lt,
      natDegree_X_pow]
    rw [natDegree_X,natDegree_X_pow]
    omega
  have hm : Q.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast
    (show 1 < k + 1 by omega))
  let c : Fin (k+1) → ℂ := fun i => Q.coeff i
  let B := withLeading c A
  have he : B.Q k = Q := (withLeading_top c A).trans (monicPolynomial_of_coeff hdeg hm)
  have hh (b : Fin (k+1) → ℂ) : withLeading b B = withLeading b A := by
    suffices h : (withLeading b B).Q = (withLeading b A).Q by
      cases e₁ : withLeading b B
      cases e₂ : withLeading b A
      rw [e₁,e₂] at h
      simp_all only
    funext j
    by_cases hv : j = k <;> simp [B,withLeading,hv]
  have h := uniform_determinant B hk (arm_multiplicity hk he B.monic)
  have heq : normalizedDet B = normalizedDet A := by
    funext n x
    simp only [normalizedDet,jointDet,hh]
  rwa [heq] at h

end HeunSpectralTrees
