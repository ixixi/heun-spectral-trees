module

public import HeunSpectralTrees.Selection.SectorRoots
import Mathlib.Tactic.Linarith

/-!
# Departure angle of an oriented pair from the exact count of enclosed roots
-/

@[expose] public section

open Polynomial Filter Topology Set
open scoped Real Classical
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t w : ℂ} {ι : Type*} [Finite ι]
    {Γ : ι → ℝ → ℂ} {i j : ι} {a b c d : ℝ}

theorem sector_pair_count
    (hγ : ∀ i, IsShortestRay k (rootPolynomial ξ) t (Γ i))
    (hinj : Function.Injective Γ) (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ht : (rootPolynomial ξ).eval t ≠ 0)
    (hA : RadialAngles (Γ i) t a b) (hC : RadialAngles (Γ j) t c d)
    (h : a-c ∈ Ioo 0 (2*π)) :
    ((Finset.univ.filter (fun l ↦ turnValue (Γ i) (ξ l) < turnValue (Γ j) (ξ l))).card : ℝ)
      = (k+1:ℝ)*(a-c)/(2*π) := by
  let : Nonempty ι := ⟨i⟩
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  have hξ (l) : ξ l ∈ rayComplement Γ := fun m ↦ rank_root_off_ray (hγ m) hk hm ht l
  have hgap := hA.order hC (hγ i) (hγ j) hk hd hQ hm h
  have he := hA.turn_gap hC (hγ i) (hγ j) hk hd hQ hm (roots_rootPolynomial ξ)
    (fun l ↦ turnValue_spec (hγ i) hk hd hQ hm (hξ l i))
    (fun l ↦ turnValue_spec (hγ j) hk hd hQ hm (hξ l j))
  rw [Finset.natCast_card_filter,← he]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases turnDifference_cases hγ hinj hk hd hQ hm (hξ l) hA hC h with h'|h'
  · rw [ite_eq_right (show ¬ turnValue (Γ i) (ξ l) < turnValue (Γ j) (ξ l) by
      linarith [hgap.1]),h',sub_self,zero_div]
  · rw [ite_eq_left (show turnValue (Γ i) (ξ l) < turnValue (Γ j) (ξ l) by
      linarith [hgap.2]),h',sub_sub_cancel,div_self Real.two_pi_pos.ne']

theorem sector_root_count [Nontrivial ι]
    (hγ : ∀ i, IsShortestRay k (rootPolynomial ξ) t (Γ i))
    (hinj : Function.Injective Γ) (hk : 0 < k)
    (hm : ∀ z : ℂ, (rootPolynomial ξ).rootMultiplicity z < k)
    (ht : (rootPolynomial ξ).eval t ≠ 0) (hw : w ∈ rayComplement Γ) :
    ∃ i j a b c d, RadialAngles (Γ i) t a b ∧ RadialAngles (Γ j) t c d ∧ a-c ∈ Ioo 0 (2*π) ∧
      (∀ y ∈ rayComplement Γ, y ∈ connectedComponentIn (rayComplement Γ) w ↔
        turnValue (Γ i) y < turnValue (Γ j) y) ∧
      (k+1:ℝ)*(a-c)/(k:ℝ) = 2*π *
        ((Finset.univ.filter (fun l ↦ ξ l ∈ connectedComponentIn (rayComplement Γ) w)).card : ℝ) /
          (k:ℝ) := by
  have hd := natDegree_rootPolynomial ξ
  have hQ := monic_rootPolynomial ξ
  have hξ (l) : ξ l ∈ rayComplement Γ := fun m ↦ rank_root_off_ray (hγ m) hk hm ht l
  obtain ⟨i,j,h₁,h₂⟩ := sector_identification hγ hinj hk hd hQ hm hw
  have hij : i ≠ j := by
    intro he
    obtain ⟨r,hr⟩ := exists_ne i
    obtain ⟨a,b,c,d,hA,hC,h⟩ := sector_pair (hγ r) (hγ i) (hinj.ne hr) hk hd hQ hm ht
    have hc := sector_pair_count hγ hinj hk hm ht hA hC h
    have ht' : ∀ l, turnValue (Γ r) (ξ l) - turnValue (Γ i) (ξ l) =
        turnValue (Γ r) w - turnValue (Γ i) w := fun l ↦
      turnDifference_constant hγ hk hd hQ hm hw
        ((h₂ _ (hξ l)).mpr (by rw [he,sub_self,sub_self])) r i
    by_cases hh : turnValue (Γ r) w < turnValue (Γ i) w
    · have hall (l) : turnValue (Γ r) (ξ l) < turnValue (Γ i) (ξ l) := by linarith [ht' l]
      simp only [hall,Finset.filter_true,Finset.card_univ,Fintype.card_fin,
        Nat.cast_add,Nat.cast_one] at hc
      have hx := mul_lt_mul_of_pos_left h.2 (show 0 < (k+1:ℝ) by positivity)
      exact (div_lt_iff₀ Real.two_pi_pos |>.mpr hx).ne hc.symm
    · have hall (l) : ¬ turnValue (Γ r) (ξ l) < turnValue (Γ i) (ξ l) := by linarith [ht' l]
      simp only [hall,Finset.filter_false,Finset.card_empty,Nat.cast_zero] at hc
      exact (div_pos (mul_pos (show 0 < (k+1:ℝ) by positivity) h.1) Real.two_pi_pos).ne hc
  obtain ⟨a,b,c,d,hA,hC,h⟩ := sector_pair (hγ i) (hγ j) (hinj.ne hij) hk hd hQ hm ht
  have hgap := hA.order hC (hγ i) (hγ j) hk hd hQ hm h
  have hw' := (turnDifference_cases hγ hinj hk hd hQ hm hw hA hC h).resolve_left
    (by linarith [hgap.1,h₁.resolve_left hij])
  have he (y) (hy : y ∈ rayComplement Γ) : y ∈ connectedComponentIn (rayComplement Γ) w ↔
      turnValue (Γ i) y < turnValue (Γ j) y := by
    rw [h₂ y hy,hw']
    rcases turnDifference_cases hγ hinj hk hd hQ hm hy hA hC h with hh|hh <;>
      constructor <;> intro <;> linarith [hgap.1,hgap.2]
  refine ⟨i,j,a,b,c,d,hA,hC,h,he,?_⟩
  have hs := sector_pair_count hγ hinj hk hm ht hA hC h
  simp_rw [fun l ↦ he _ (hξ l)]
  rw [hs,mul_div_cancel₀ _ Real.two_pi_pos.ne']

end HeunSpectralTrees.Selection
