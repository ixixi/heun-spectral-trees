module

public import HeunSpectralTrees.Geometry.Cone
public import Mathlib.Topology.Constructions

/-! # Monic polynomials in labelled root coordinates -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ}

def rootPolynomial (ξ : Fin (k+1) → ℂ) : Polynomial ℂ := ∏ i, (X - C (ξ i))

theorem monic_rootPolynomial (ξ : Fin (k+1) → ℂ) : (rootPolynomial ξ).Monic :=
  monic_prod_X_sub_C _ _

theorem eval_rootPolynomial (ξ : Fin (k+1) → ℂ) (z : ℂ) :
    (rootPolynomial ξ).eval z = ∏ i, (z - ξ i) := by
  simp only [rootPolynomial,eval_prod,eval_sub,eval_X,eval_C]

theorem rootPolynomial_eq_prod (ξ : Fin (k+1) → ℂ) :
    rootPolynomial ξ = ((↑(List.ofFn ξ) : Multiset ℂ).map (fun z => X - C z)).prod := by
  rw [← Fin.univ_val_map, Multiset.map_map]
  rfl

theorem roots_rootPolynomial (ξ : Fin (k+1) → ℂ) :
    (rootPolynomial ξ).roots = ↑(List.ofFn ξ) := by
  rw [rootPolynomial_eq_prod,roots_multiset_prod_X_sub_C]

theorem natDegree_rootPolynomial (ξ : Fin (k+1) → ℂ) :
    (rootPolynomial ξ).natDegree = k+1 := by
  rw [← IsAlgClosed.card_roots_eq_natDegree,roots_rootPolynomial]
  simp

theorem rootPolynomial_of_monic (hQ : Q.Monic) {ξ : Fin (k+1) → ℂ}
    (h : Q.roots = ↑(List.ofFn ξ)) : rootPolynomial ξ = Q := by
  rw [rootPolynomial_eq_prod,← h]
  exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQ
    IsAlgClosed.card_roots_eq_natDegree

theorem multiplicity_rootPolynomial (ξ : Fin (k+1) → ℂ) (z : ℂ) :
    (rootPolynomial ξ).rootMultiplicity z =
      (Finset.univ.filter fun i => z = ξ i).card := by
  rw [← count_roots, roots_rootPolynomial,← Fin.univ_val_map,Multiset.count_map]
  rfl

theorem eventually_refines_labels (ξ : Fin (k+1) → ℂ) :
    ∀ᶠ η in 𝓝 ξ, ∀ i j, η i = η j → ξ i = ξ j := by
  simp only [eventually_all]
  intro i j
  by_cases h : ξ i = ξ j
  · exact Eventually.of_forall fun _ _ => h
  · have hn : ∀ᶠ η in 𝓝 ξ, η i ≠ η j := (isClosed_eq
      (continuous_apply i) (continuous_apply j)).isOpen_compl.mem_nhds h
    exact hn.mono fun _ hu he => False.elim (hu he)

theorem eventually_multiplicity_lt {ξ : Fin (k+1) → ℂ}
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k) :
    ∀ᶠ η in 𝓝 ξ, ∀ z : ℂ, (rootPolynomial η).rootMultiplicity z < k := by
  filter_upwards [eventually_refines_labels ξ] with η hη z
  rw [multiplicity_rootPolynomial]
  by_cases hz : ∃ i, z = η i
  · obtain ⟨i,rfl⟩ := hz
    have h := hm (ξ i)
    rw [multiplicity_rootPolynomial] at h
    exact lt_of_le_of_lt (Finset.card_le_card fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hη i j (Finset.mem_filter.mp hj).2⟩) h
  · have h : ∀ i, z ≠ η i := not_exists.mp hz
    simpa [h] using (Nat.zero_le _).trans_lt (hm z)

end HeunSpectralTrees.Geometry
