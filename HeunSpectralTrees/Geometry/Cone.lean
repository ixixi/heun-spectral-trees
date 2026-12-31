module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-! # Noncollinear configurations and cone exponents -/

public section
open Polynomial

namespace HeunSpectralTrees.Geometry

variable {k : ℕ} {Q : Polynomial ℂ}

/-- Label all roots of the polynomial, without suppressing multiplicities. -/
theorem exists_root_labels (hd : Q.natDegree = k + 1) :
    ∃ ξ : Fin (k+1) → ℂ, Q.roots = ↑(List.ofFn ξ) := by
  have hlist (l : List ℂ) (n : ℕ) (hlen : l.length = n) :
      ∃ ξ : Fin n → ℂ, l = List.ofFn ξ := by
    subst n
    exact ⟨l.get, (List.ofFn_get l).symm⟩
  obtain ⟨ξ, hξ⟩ := hlist Q.roots.toList (k+1) (by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hd])
  exact ⟨ξ, by rw [← hξ, Multiset.coe_toList]⟩

/-- Labelled roots and the underlying set give the same collinearity test. -/
theorem rootSet_eq_range {ξ : Fin (k+1) → ℂ} (hξ : Q.roots = ↑(List.ofFn ξ)) :
    (Q.roots.toFinset : Set ℂ) = Set.range ξ := by
  ext z
  rw [Finset.mem_coe, Multiset.mem_toFinset, hξ, Multiset.mem_coe, List.mem_ofFn']

/-- There are at least two entries different from each given point in a
noncollinear multiset. Both cardinalities count repetitions. -/
theorem two_other_roots {s : Multiset ℂ}
    (hn : ¬ Collinear ℝ (s.toFinset : Set ℂ)) (z : ℂ) :
    s.count z + 2 ≤ s.card := by
  let t := s.filter (fun x => ¬z = x)
  have he : s.count z + t.card = s.card := by
    rw [Multiset.count_eq_card_filter_eq]
    exact (Multiset.card_add _ _).symm.trans
      (congrArg Multiset.card (Multiset.filter_add_not (z = ·) s))
  have ht : 2 ≤ t.card := by
    by_contra h
    have hcov : ∃ w : ℂ, ∀ x ∈ t, x = w := by
      rcases (show t.card = 0 ∨ t.card = 1 by omega) with h₀ | h₁
      · exact ⟨z, by simp [Multiset.card_eq_zero.mp h₀]⟩
      · obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp h₁
        exact ⟨w, by simp [hw]⟩
    obtain ⟨w, hw⟩ := hcov
    apply hn
    apply (collinear_pair ℝ z w).subset
    intro x hx
    by_cases hzx : z = x
    · exact Set.mem_insert_iff.mpr (Or.inl hzx.symm)
    · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr
        (hw x (Multiset.mem_filter.mpr ⟨Multiset.mem_toFinset.mp hx, hzx⟩))))
  omega

/-- Degree alone bounds every multiplicity, without requiring a splitting
witness or a simple-root hypothesis. -/
theorem multiplicity_lt_order (hd : Q.natDegree = k + 1)
    (hn : ¬ Collinear ℝ (Q.roots.toFinset : Set ℂ)) (z : ℂ) :
    Q.rootMultiplicity z < k := by
  have h := (two_other_roots hn z).trans Q.card_roots'
  rw [count_roots, hd] at h
  omega

/-- Cone angle, in turns, at a root of multiplicity `m` away from the moving mark. -/
noncomputable def rootTurns (k m : ℕ) : ℝ := 1 - (m : ℝ) / k

/-- The exponent λ of §5, after cancellation of a common linear factor. -/
noncomputable def canceledTurns (k m : ℕ) : ℝ := 1 + (1 - (m : ℝ)) / k

/-- Strictly positive cone angle below a full turn at each fixed root.
After cancellation it reaches a full turn exactly at simple roots. -/
theorem turns_at_root (hd : Q.natDegree = k + 1)
    (hn : ¬ Collinear ℝ (Q.roots.toFinset : Set ℂ)) {z : ℂ}
    (hz : z ∈ Q.roots) :
    0 < rootTurns k (Q.rootMultiplicity z) ∧
    rootTurns k (Q.rootMultiplicity z) < canceledTurns k (Q.rootMultiplicity z) ∧
    canceledTurns k (Q.rootMultiplicity z) ≤ 1 ∧
    (canceledTurns k (Q.rootMultiplicity z) = 1 ↔ Q.rootMultiplicity z = 1) := by
  have h₁ : 1 ≤ Q.rootMultiplicity z := by
    rw [← count_roots]
    exact Multiset.count_pos.mpr hz
  have h₂ := multiplicity_lt_order hd hn z
  have hk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hm : 1 ≤ (Q.rootMultiplicity z : ℝ) := by exact_mod_cast h₁
  have hmk : (Q.rootMultiplicity z : ℝ) < k := by exact_mod_cast h₂
  unfold rootTurns canceledTurns
  refine ⟨sub_pos.mpr ((div_lt_one hk).mpr hmk), ?_, ?_, ?_⟩
  · rw [sub_div]
    linarith [one_div_pos.mpr hk]
  · exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) hk.le)
  · rw [add_eq_left, div_eq_zero_iff, or_iff_left hk.ne', sub_eq_zero, eq_comm]
    exact_mod_cast Iff.rfl

/-- Candidate departure directions in (3.1), counted without repetitions. -/
noncomputable def departureDirections (k : ℕ) (q : ℂ) : Finset ℂ :=
  nthRootsFinset (k+1) (q / (‖q‖ : ℂ))

theorem mem_departureDirections {d q : ℂ} :
    d ∈ departureDirections k q ↔ d ^ (k+1) = q / (‖q‖ : ℂ) :=
  mem_nthRootsFinset (Nat.succ_pos _) _

theorem card_departureDirections_le (k : ℕ) (q : ℂ) :
    (departureDirections k q).card ≤ k + 1 := by
  rw [departureDirections, nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)

end HeunSpectralTrees.Geometry

