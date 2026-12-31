module

public import HeunSpectralTrees.Main.NoTurn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Common outer disks and logarithmic derivatives for bounded root families -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial Filter Topology Bornology Set Geometry

variable {k : ℕ} {A : Operator k} {B : ℝ}

def rootsBounded (A : Operator k) (B : ℝ) : Prop :=
  ∀ ξ ∈ (A.Q k).roots, ‖ξ‖ ≤ B

theorem rootsBounded.no_root (hb : A.rootsBounded B) {z : ℂ} (hz : B < ‖z‖) :
    (A.Q k).eval z ≠ 0 :=
  fun e => hz.not_ge (hb z ((mem_roots A.monic.ne_zero).mpr e))

theorem rootsBounded.eval_bound (hb : A.rootsBounded B)
    {z : ℂ} {C : ℝ} (hz : ‖z‖ ≤ C) : ‖(A.Q k).eval z‖ ≤ (C+B)^(k+1) := by
  have h (s : Multiset ℂ) (hs : ∀ ξ ∈ s, ‖ξ‖ ≤ B) :
      ‖(s.map (fun ξ => z-ξ)).prod‖ ≤ (C+B)^s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons ξ s ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ',mul_comm]
      have hξ := (norm_sub_le z ξ).trans (add_le_add hz (hs ξ (Multiset.mem_cons_self _ _)))
      rw [mul_comm]
      exact mul_le_mul hξ (ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))) (norm_nonneg _)
        ((norm_nonneg _).trans hξ)
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots z,A.monic.leadingCoeff,one_mul,
    ← A.degree_top,← IsAlgClosed.card_roots_eq_natDegree]
  exact h _ hb

theorem rootsBounded.ratio_bound (hb : A.rootsBounded B) (hB : 0 < B)
    {z : ℂ} (hz : B < ‖z‖) :
    ‖z * (A.Q k).derivative.eval z / (A.Q k).eval z - ((k:ℂ)+1)‖ ≤
      ((k:ℝ)+1) * (B/(‖z‖-B)) := by
  have h (s : Multiset ℂ) (hs : ∀ ξ ∈ s, ‖ξ‖ ≤ B) :
      ‖z * (s.map (fun ξ => 1/(z-ξ))).sum - (s.card:ℂ)‖ ≤ (s.card:ℝ) * (B/(‖z‖-B)) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons ξ s ih =>
      have hξ := hs ξ (Multiset.mem_cons_self _ _)
      have he : z-ξ ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne norm (hξ.trans_lt hz).ne')
      have hb' : ‖z*(1/(z-ξ)) - 1‖ ≤ B/(‖z‖-B) := by
        rw [← mul_div_assoc,mul_one,div_sub_one he,sub_sub_cancel,norm_div]
        exact div_le_div₀ hB.le hξ (sub_pos.mpr hz)
          ((sub_le_sub_left hξ _).trans (norm_sub_norm_le _ _))
      rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_succ,Nat.cast_succ,
        add_mul,one_mul,mul_add,add_comm (s.card:ℂ),add_sub_add_comm]
      exact (norm_add_le _ _).trans (by
        rw [add_comm ((s.card:ℝ) * _)]
        exact add_le_add hb' (ih fun y hy => hs y (Multiset.mem_cons_of_mem hy)))
  have he := h _ hb
  rw [IsAlgClosed.card_roots_eq_natDegree,A.degree_top,Nat.cast_succ,Nat.cast_succ] at he
  rw [mul_div_assoc, (IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero (hb.no_root hz)]
  exact he

def outerThreshold (k : ℕ) (B : ℝ) : ℝ := B + 2*((k:ℝ)+1)*B

theorem rootsBounded.ratio (hb : A.rootsBounded B) (hB : 0 < B)
    {z : ℂ} (hz : outerThreshold k B < ‖z‖) :
    (k:ℝ) + 1/2 < (z * (A.Q k).derivative.eval z / (A.Q k).eval z).re := by
  unfold outerThreshold at hz
  have h₀ : B < ‖z‖ := by linarith [show 0 < 2*((k:ℝ)+1)*B by positivity]
  have h := hb.ratio_bound hB h₀
  have h₁ : ((k:ℝ)+1)*(B/(‖z‖-B)) < 1/2 := by
    rw [← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr h₀)]
    linarith
  have h₂ := (neg_le_abs _).trans_lt ((Complex.abs_re_le_norm _).trans_lt (h.trans_lt h₁))
  rw [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.natCast_re] at h₂
  linarith

end HeunSpectralTrees.Operator
