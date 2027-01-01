module

public import HeunSpectralTrees.Finite.Turns
public import Mathlib.Algebra.Order.SuccPred

@[expose] public section

/-! # Every nonincident vertex is strictly to the right of a side -/

namespace HeunSpectralTrees.Finite

open scoped ComplexConjugate Real
open Fin.NatCast
open Set

noncomputable section

variable {k : ℕ}

def edge (S : Fin (k+1) → ℂ) (j : Fin (k+1)) := S (j+1)-S j

def chord (S : Fin (k+1) → ℂ) (j : Fin (k+1)) (n : ℕ) :=
  S (j+(n : Fin (k+1)))-S j

def side (S : Fin (k+1) → ℂ) (j : Fin (k+1)) (n : ℕ) :=
  (conj (edge S j)*chord S j n).im

theorem side_one (S : Fin (k+1) → ℂ) (j : Fin (k+1)) : side S j 1 = 0 := by
  simp [side,chord,edge]
  ring

theorem side_end (S : Fin (k+1) → ℂ) (j : Fin (k+1)) : side S j (k+1) = 0 := by
  simp only [side,chord,Fin.natCast_self,add_zero,sub_self,mul_zero,Complex.zero_im]

theorem side_step (S : Fin (k+1) → ℂ) (j : Fin (k+1)) (n : ℕ) :
    side S j (n+1) = side S j n + (conj (edge S j)*edge S (j+(n : Fin (k+1)))).im := by
  have he : chord S j (n+1) = chord S j n + edge S (j+(n : Fin (k+1))) := by
    rw [chord,chord,edge,Nat.cast_succ,← add_assoc]
    abel
  rw [side,he,mul_add,Complex.add_im,side]

theorem Clockwise.cross {V : Fin (k+1) → ℂ} (h : Clockwise V)
    (j : Fin (k+1)) (n : ℕ) :
    (conj (V j)*V (j+(n : Fin (k+1)))).im =
      -Real.sin (arc V j n) * ‖conj (V j)*V (j+(n : Fin (k+1)))‖ := by
  let z := conj (V j)*V (j+(n : Fin (k+1)))
  have hc : conj (V j) ≠ 0 := by simpa using h.nz j
  have hz : z ≠ 0 := mul_ne_zero hc (h.nz _)
  have harg : (z.arg : Real.Angle) = ↑(-arc V j n) := by
    unfold z
    rw [Complex.arg_mul_coe_angle hc (h.nz _),Complex.arg_conj_coe_angle,
      Real.Angle.coe_neg,h.angle]
    abel
  have hs : Real.sin z.arg = -Real.sin (arc V j n) := by
    rw [← Real.Angle.sin_coe,harg,Real.Angle.sin_coe,Real.sin_neg]
  rw [Complex.sin_arg] at hs
  exact (div_eq_iff (norm_ne_zero_iff.mpr hz)).mp hs

theorem side_negative {S : Fin (k+1) → ℂ} (h : Clockwise (edge S))
    (ht : ∑ i, turns (edge S) i = 2*π) (j : Fin (k+1)) {n : ℕ}
    (hn : 1 < n) (hn' : n < k+1) : side S j n < 0 := by
  have hp (a : ℕ) : 0 < ‖conj (edge S j)*edge S (j+(a : Fin (k+1)))‖ :=
    norm_pos_iff.mpr (mul_ne_zero (by simpa using h.nz j) (h.nz _))
  rcases le_or_gt (arc (edge S) j n) π with ha|ha
  · have hd : StrictAntiOn (side S j) (Icc 1 n) := by
      refine strictAntiOn_of_add_one_lt ordConnected_Icc fun a _ hx hy => ?_
      have h0 := h.increasing j (show 0 < a by have := hx.1; omega)
      rw [arc_zero] at h0
      have h1 := (h.increasing j (show a < n from hy.2)).trans_le ha
      rw [side_step,h.cross]
      exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos
        (neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi h0 h1)) (hp a))
    simpa only [side_one] using hd (left_mem_Icc.mpr hn.le) (right_mem_Icc.mpr hn.le) hn
  · have hd : StrictMonoOn (side S j) (Icc n (k+1)) := by
      refine strictMonoOn_of_lt_add_one ordConnected_Icc fun a _ hx hy => ?_
      have h0 := ha.trans_le ((h.increasing j).monotone hx.1)
      have h1 := h.increasing j (show a < k+1 from hy.2)
      rw [arc_cycle,ht] at h1
      have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1)
        (show 2*π-arc (edge S) j a < π by linarith only [h0])
      rw [Real.sin_two_pi_sub] at hs
      rw [side_step,h.cross]
      exact lt_add_of_pos_right _ (mul_pos hs (hp a))
    simpa only [side_end] using hd (left_mem_Icc.mpr hn'.le) (right_mem_Icc.mpr hn'.le) hn'

end
end HeunSpectralTrees.Finite
