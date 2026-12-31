module
public import HeunSpectralTrees.LowRadial.Gap
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

/-! # The open arc between two moving gaps avoids all other directions -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowRadial
open Complex Real Set

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)}

theorem lifts_mono (hb : ∀ r, gap Q r ∈ Icc 0 π) : Monotone (fun r => (Q r).im) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro r
  have h := (hb r.castSucc).1
  have he : r.castSucc+1 = r.succ := by
    apply Fin.ext
    rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last _)]
    rfl
  unfold gap at h
  rw [ite_eq_right (Fin.castSucc_lt_last _).ne,add_zero,he] at h
  exact sub_nonneg.mp h

theorem strict_step (hb : ∀ r, gap Q r ∈ Icc 0 π) (hi : 0 < gap Q i) (h : i < j) :
    (Q i).im < (Q j).im := by
  have he : i < Fin.last k := h.trans_le j.le_last
  have hs : i+1 ≤ j := by
    rw [Fin.le_def,Fin.val_add_one_of_lt he]
    exact h
  unfold gap at hi
  rw [ite_eq_right he.ne,add_zero] at hi
  exact (sub_pos.mp hi).trans_le (lifts_mono hb hs)

theorem full_turn (hb : ∀ r, gap Q r ∈ Icc 0 π) :
    (Q (Fin.last k)).im ≤ (Q 0).im + 2*π := by
  have h := (hb (Fin.last k)).1
  unfold gap at h
  rw [Fin.last_add_one,ite_eq_left rfl] at h
  linarith

theorem before_end (hb : ∀ r, gap Q r ∈ Icc 0 π) (hj : 0 < gap Q j) :
    (Q j).im < (Q 0).im + 2*π := by
  rcases j.le_last.eq_or_lt with h|h
  · subst j
    unfold gap at hj
    rw [Fin.last_add_one,ite_eq_left rfl] at hj
    linarith
  · exact (strict_step hb hj h).trans_le (full_turn hb)

theorem exp_ne_lift {z w : ℂ} (h₁ : z.im < w.im) (h₂ : w.im < z.im+2*π) :
    Complex.exp z ≠ Complex.exp w := by
  intro e
  let u := (w.im-π:ℝ)
  have hz : (z-(u:ℂ)*I).im = z.im-u := by simp
  have hw : (w-(u:ℂ)*I).im = π := by simp [u]
  have he : Complex.exp (w-(u:ℂ)*I) = Complex.exp (z-(u:ℂ)*I) := by
    rw [Complex.exp_sub,Complex.exp_sub,e]
  have eq : w-(u:ℂ)*I = z-(u:ℂ)*I := by
    refine Complex.exp_inj_of_neg_pi_lt_of_le_pi ?_ ?_ ?_ ?_ he
    · rw [hw]; linarith [Real.pi_pos]
    · rw [hw]
    · rw [hz]; unfold u; linarith
    · rw [hz]; unfold u; linarith
  exact h₁.ne (congrArg Complex.im (sub_left_inj.mp eq)).symm

end HeunSpectralTrees.LowRadial
