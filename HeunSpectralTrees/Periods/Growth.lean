module

public import HeunSpectralTrees.Periods.Laurent
public import HeunSpectralTrees.Periods.Ray
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Growth of a single-valued homogeneous solution at infinity

Divide the equation by t and scale each derivative by the corresponding
power of t. The resulting top coefficient is bounded away from zero.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Bornology Finset
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {g : ℂ → ℂ} {t : ℂ}

/-- Coefficient of scaled derivative k - j in t⁻¹ L at x = 1/t. -/
def reciprocalCoeff (k : ℕ) (Q : ℂ[X]) (j : ℕ) (x : ℂ) :=
  ((k : ℂ) + 1 - j) / ((j.factorial : ℂ) * rising (alpha k) (k - j)) *
    (derivative^[j] Q).reverse.eval x

def scaledJet (g : ℂ → ℂ) (t : ℂ) (r : ℕ) := t ^ r * iteratedDeriv r g t

def lowerJet (k : ℕ) (g : ℂ → ℂ) (t : ℂ) : Fin k → ℂ :=
  fun r => scaledJet g t r

theorem pf_scaled (hQ : Q.natDegree = k + 1) (ht : t ≠ 0) (g : ℂ → ℂ) :
    t⁻¹ * pfOperator k Q g t =
    ∑ j ∈ range (k + 1), reciprocalCoeff k Q j t⁻¹ * scaledJet g t (k - j) := by
  unfold pfOperator reciprocalCoeff scaledJet
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk := Nat.le_of_lt_succ (mem_range.mp hj)
  let _ : Invertible t := invertibleOfNonzero ht
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) t (derivative^[j] Q)
  rw [invOf_eq_inv, eval₂_id, eval₂_id, degree_derivative_iterate,
    hQ, show k + 1 - j = k - j + 1 by omega, pow_succ] at h
  rw [← h]
  field_simp

/-- A uniform bound for the sum of the absolute values of the normalized
lower coefficients in the differential equation. -/
theorem lower_weights_bounded (hk : 2 ≤ k)
    (hQ : Q.natDegree = k + 1) (hm : Q.Monic) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ z in cobounded ℂ, reciprocalCoeff k Q 0 z⁻¹ ≠ 0 ∧
      (∑ j ∈ range k, ‖reciprocalCoeff k Q (j + 1) z⁻¹‖) /
        ‖reciprocalCoeff k Q 0 z⁻¹‖ ≤ L := by
  have hc (j : ℕ) : Continuous (reciprocalCoeff k Q j) :=
    continuous_const.mul (show Continuous (fun x => (derivative^[j] Q).reverse.eval x) from
      continuous_iff_continuousAt.mpr fun x => ((derivative^[j] Q).reverse.hasDerivAt x).continuousAt)
  have hn : reciprocalCoeff k Q 0 0 ≠ 0 := by
    unfold reciprocalCoeff
    rw [leading_pf_coefficient hQ hm (Nat.zero_le k)]
    simp only [Nat.sub_zero, Nat.choose_self, Nat.cast_one, mul_one]
    exact div_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) (rising_alpha_ne_zero hk _)
  let W := fun w => (∑ j ∈ range k, ‖reciprocalCoeff k Q (j + 1) w‖) /
    ‖reciprocalCoeff k Q 0 w‖
  have hW : ContinuousAt W 0 :=
    (continuous_finsetSum (range k) (fun j _ => (hc (j + 1)).norm)).continuousAt.div
      (hc 0).norm.continuousAt (norm_ne_zero_iff.mpr hn)
  refine ⟨max 1 (W 0 + 1), le_max_left _ _, ?_⟩
  refine tendsto_inv₀_cobounded.eventually (show ∀ᶠ x in 𝓝 (0 : ℂ),
    reciprocalCoeff k Q 0 x ≠ 0 ∧ W x ≤ max 1 (W 0 + 1) from ?_)
  filter_upwards [(hc 0).continuousAt.eventually_ne hn,
    hW.eventually (gt_mem_nhds (lt_add_one (W 0)))] with x hx hs
  exact ⟨hx, le_trans (le_of_lt hs) (le_max_right _ _)⟩

theorem highest_jet_bound (hQ : Q.natDegree = k + 1)
    (ht : t ≠ 0) (he : pfOperator k Q g t = 0) {L : ℝ}
    (hn : reciprocalCoeff k Q 0 t⁻¹ ≠ 0)
    (hl : (∑ j ∈ range k, ‖reciprocalCoeff k Q (j + 1) t⁻¹‖) /
      ‖reciprocalCoeff k Q 0 t⁻¹‖ ≤ L) :
    ‖scaledJet g t k‖ ≤ L * ‖lowerJet k g t‖ := by
  have h := (pf_scaled hQ ht g).symm
  rw [he, mul_zero, Finset.sum_range_succ', Nat.sub_zero, add_comm] at h
  have h' := eq_neg_of_add_eq_zero_left h
  let a := fun j => reciprocalCoeff k Q j t⁻¹
  have hh : ‖a 0‖ * ‖scaledJet g t k‖ ≤
      (∑ j ∈ range k, ‖a (j + 1)‖) * ‖lowerJet k g t‖ := by
    rw [← norm_mul, h', norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjk := mem_range.mp hj
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (lowerJet k g t)
      ⟨k - (j + 1), by omega⟩) (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
  refine hh.trans ?_
  rw [← mul_assoc, mul_comm _ L]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (norm_pos_iff.mpr hn)).mp hl) (norm_nonneg _)

end HeunSpectralTrees.Periods
