module

public import HeunSpectralTrees.Selection.Pencil
public import HeunSpectralTrees.Selection.Potentials
import Mathlib.Tactic.Linarith

/-!
# A local bound for normalized log determinants from spectral exclusion

The degree on a complex line does not exceed the dimension of the matrix,
including lines on which the degree drops. The root bound gives a uniform
modulus of continuity independent of that dimension.
-/

@[expose] public noncomputable section

open Polynomial Real

namespace HeunSpectralTrees.Selection

private theorem log_diff_le {a b d r : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hb : r ≤ b) (hd : 0 ≤ d) (hle : a - b ≤ d) :
    log a - log b ≤ d / r := by
  have hb' := hr.trans_le hb
  rw [← log_div ha.ne' hb'.ne']
  refine (log_le_sub_one_of_pos (div_pos ha hb')).trans ?_
  rw [div_sub_one hb'.ne']
  exact div_le_div₀ hd hle hr hb

private theorem log_factor_bound {r : ℝ} {z x : ℂ}
    (hr : 0 < r) (hx : r ≤ ‖x‖) (hz : ‖z‖ ≤ r/2) :
    |log ‖z-x‖ - log ‖0-x‖| ≤ ‖z‖ / (r/2) := by
  have h₁ := norm_sub_norm_le (z-x) (0-x)
  have h₂ := norm_sub_norm_le (0-x) (z-x)
  rw [sub_sub_sub_cancel_right, sub_zero] at h₁
  rw [sub_sub_sub_cancel_right, show ‖(0 : ℂ)-z‖ = ‖z‖ by simp] at h₂
  have h₃ : r/2 ≤ ‖0-x‖ := by rw [zero_sub, norm_neg]; linarith
  have h₄ : r/2 ≤ ‖z-x‖ := by
    rw [zero_sub, norm_neg] at h₂
    linarith
  rw [abs_sub_le_iff]
  exact ⟨log_diff_le (half_pos hr) ((half_pos hr).trans_le h₄) h₃ (norm_nonneg _) h₁,
    log_diff_le (half_pos hr) ((half_pos hr).trans_le h₃) h₄ (norm_nonneg _) h₂⟩

private theorem log_multiset_bound {r : ℝ} {z : ℂ}
    (m : Multiset ℂ) (hr : 0 < r) (hm : ∀ x ∈ m, r ≤ ‖x‖) (hz : ‖z‖ ≤ r/2) :
    |(m.map fun x ↦ log ‖z-x‖).sum - (m.map fun x ↦ log ‖0-x‖).sum| ≤
      (m.card : ℝ) * (‖z‖/(r/2)) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    have h₁ := log_factor_bound hr (hm x (Multiset.mem_cons_self x m)) hz
    have h₂ := ih (fun y hy ↦ hm y (Multiset.mem_cons_of_mem hy))
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
      add_sub_add_comm, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm ((m.card : ℝ) * _)]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem normalized_log_eval_bound {p : ℂ[X]} {d : ℕ} {r : ℝ} {z : ℂ}
    (hd : 0 < d) (hp : p.natDegree ≤ d)
    (hr : 0 < r) (hne : ∀ w : ℂ, ‖w‖ < r → p.eval w ≠ 0) (hz : ‖z‖ ≤ r/2) :
    |log ‖p.eval z‖ / d - log ‖p.eval 0‖ / d| ≤ ‖z‖ / (r/2) := by
  by_cases hp₀ : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hp₀, eval_C, eval_C, sub_self, abs_zero]
    positivity
  have hzero := hne 0 (by simpa)
  have hn : p ≠ 0 := by intro h; exact hzero (by simp [h])
  have hm (x : ℂ) (hx : x ∈ p.roots) : r ≤ ‖x‖ :=
    not_lt.mp fun h ↦ hne x h ((mem_roots hn).mp hx)
  have hval (w : ℂ) (hw : p.eval w ≠ 0) :
      log ‖p.eval w‖ - log ‖p.leadingCoeff‖ = (p.roots.map fun x ↦ log ‖w-x‖).sum := by
    have h := log_eval_div_leadingCoeff (Nat.pos_of_ne_zero hp₀) hw
    rw [norm_div, log_div (norm_ne_zero_iff.mpr hw)
      (norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hn)), zeroLog,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp₀)] at h
    exact h
  have hbound := log_multiset_bound p.roots hr hm hz
  rw [← hval z (hne z (hz.trans_lt (half_lt_self hr))), ← hval 0 hzero,
    sub_sub_sub_cancel_right, ← (IsAlgClosed.splits _).natDegree_eq_card_roots] at hbound
  rw [← sub_div, abs_div, abs_of_pos (Nat.cast_pos.mpr hd : 0 < (d : ℝ)),
      div_le_iff₀ (Nat.cast_pos.mpr hd), mul_comm]
  exact hbound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) (by positivity))

theorem normalized_log_charpoly_bound {k : ℕ} {A : ℂ → Operator k}
    (h : LeadingLine A) {u v z : ℂ} {r : ℝ} {n : ℕ}
    (hr : 0 < r) (hne : ∀ w : ℂ, ‖w‖ < r →
      ¬((A w).matrix n).charpoly.IsRoot (u + w*v)) (hz : ‖z‖ ≤ r/2) :
    |log ‖((A z).matrix n).charpoly.eval (u + z*v)‖ / ((n : ℝ)+1) -
      log ‖((A 0).matrix n).charpoly.eval u‖ / ((n : ℝ)+1)| ≤ ‖z‖/(r/2) := by
  obtain ⟨p,hp,hval⟩ := h.charpoly_eval u v n
  have hval₀ := hval 0
  rw [zero_mul, add_zero] at hval₀
  have hp' (w : ℂ) (hw : ‖w‖ < r) : p.eval w ≠ 0 := by
    rw [← hval]
    exact hne w hw
  rw [hval z, hval₀]
  simpa only [Nat.cast_succ] using
    normalized_log_eval_bound (Nat.succ_pos n) hp hr hp' hz

end HeunSpectralTrees.Selection
