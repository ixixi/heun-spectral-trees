module

public import HeunSpectralTrees.Selection.GlueBorder

/-!
# Rigidity of a quotient of continuous roots
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

theorem constant_root_ratio {X : Type*} [TopologicalSpace X] {V : Set X}
    {u v : X → ℂ} {n : ℕ} (hn : 0 < n) (hc : IsPreconnected V) (hv : V.Nonempty)
    (hu : ContinuousOn u V) (hv' : ContinuousOn v V) (hne : ∀ x ∈ V, v x ≠ 0)
    (he : ∀ x ∈ V, u x ^ n = v x ^ n) :
    ∃ b : ℂ, b ^ n = 1 ∧ ∀ x ∈ V, u x = b * v x := by
  let q := fun x ↦ u x / v x
  have hq : ContinuousOn q V := hu.div hv' hne
  have hp (x) (h : x ∈ V) : q x ^ n = 1 := by
    rw [show q x = _ from (rfl : q x = u x / v x),div_pow,he x h,
      div_self (pow_ne_zero _ (hne x h))]
  have hf : (q '' V).Finite := by
    apply (nthRootsFinset n (1:ℂ)).finite_toSet.subset
    rintro _ ⟨x,hx,rfl⟩
    exact (mem_nthRootsFinset hn _).mpr (hp _ hx)
  have hs : (q '' V).Subsingleton := Set.not_nontrivial_iff.mp fun h ↦
    (hc.image q hq).infinite_of_nontrivial h hf
  obtain ⟨x,hx⟩ := hv
  exact ⟨q x,hp x hx,fun y hy ↦ (div_eq_iff (hne y hy)).mp
    (hs (mem_image_of_mem q hy) (mem_image_of_mem q hx))⟩

end HeunSpectralTrees.Selection
