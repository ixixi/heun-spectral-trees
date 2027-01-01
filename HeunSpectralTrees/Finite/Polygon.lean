module

public import HeunSpectralTrees.Finite.Side
public import HeunSpectralTrees.Finite.Winding

@[expose] public section

/-! # Strict signs for all cyclic triples from one clockwise turn -/

namespace HeunSpectralTrees.Finite

open scoped ComplexConjugate Real
open Fin.NatCast

variable {k : ℕ}

def StrictPolygon (S : Fin (k+1) → ℂ) : Prop :=
  ∀ i j l : Fin (k+1), i ≠ j → (j-i).val < (l-i).val →
    (conj (S j-S i)*(S l-S i)).im < 0

theorem ray_trans {a x y z : ℂ}
    (hx : (conj a*x).im < 0) (hy : (conj a*y).im < 0) (hz : (conj a*z).im < 0)
    (hxy : (conj x*y).im < 0) (hyz : (conj y*z).im < 0) : (conj x*z).im < 0 := by
  have h : (conj a*x).im*(conj y*z).im+(conj a*z).im*(conj x*y).im =
      (conj a*y).im*(conj x*z).im := by
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  have h' := add_pos (mul_pos_of_neg_of_neg hx hyz) (mul_pos_of_neg_of_neg hz hxy)
  rw [h] at h'
  exact neg_of_mul_pos_right h' hy.le

theorem chord_step {S : Fin (k+1) → ℂ} (h : Clockwise (edge S))
    (ht : ∑ i, turns (edge S) i = 2*π) (j : Fin (k+1)) {n : ℕ}
    (hn : 0 < n) (hn' : n+1 < k+1) :
    (conj (chord S j n)*chord S j (n+1)).im < 0 := by
  have h₀ := side_negative h ht (j+(n : Fin (k+1))) (n := k+1-n) (by omega) (by omega)
  have h₁ : j+(n : Fin (k+1)) + ((k+1-n : ℕ) : Fin (k+1)) = j := by
    rw [add_assoc,← Nat.cast_add,Nat.add_sub_of_le (by omega : n ≤ k+1),
      Fin.natCast_self,add_zero]
  rw [side,chord,h₁,edge] at h₀
  rw [chord,chord,Nat.cast_succ,← add_assoc]
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im] at h₀ ⊢
  linarith only [h₀]

theorem chords {S : Fin (k+1) → ℂ} (h : Clockwise (edge S))
    (ht : ∑ i, turns (edge S) i = 2*π) (j : Fin (k+1)) {m n : ℕ}
    (hm : 0 < m) (hmn : m < n) (hn : n < k+1) :
    (conj (chord S j m)*chord S j n).im < 0 := by
  rcases eq_or_lt_of_le (show 1 ≤ m from hm) with he|he
  · subst m
    simpa only [chord,Nat.cast_one,side,edge] using side_negative h ht j hmn hn
  induction n, hmn using Nat.le_induction with
  | base => exact chord_step h ht j hm hn
  | succ n hmn ih =>
    exact ray_trans (side_negative h ht j he (by omega))
      (side_negative h ht j (by omega : 1 < n) (by omega))
      (side_negative h ht j (by omega : 1 < n+1) hn)
      (ih (by omega)) (chord_step h ht j (by omega) hn)

theorem polygon {S : Fin (k+1) → ℂ} (h : Clockwise (edge S))
    (ht : ∑ i, turns (edge S) i = 2*π) : StrictPolygon S := by
  intro i j l hij hjl
  have hj : 0 < (j-i).val := by
    apply Nat.pos_of_ne_zero
    intro hji
    exact hij (sub_eq_zero.mp (show j-i = 0 from Fin.ext hji)).symm
  simpa [chord] using chords h ht i hj hjl (l-i).isLt

theorem seam_polygon {S I : Fin (k+1) → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hs : ∀ i, S (i+1)-S i = a*I i)
    (ho : Clockwise I) (ht : ∑ i, turns I i = 2*π) : StrictPolygon S := by
  apply polygon
  · intro i
    rw [edge,edge,hs,hs,factor_orientation ha]
    exact ho i
  · unfold edge
    simp_rw [seam_turns ha hs]
    exact ht

end HeunSpectralTrees.Finite
