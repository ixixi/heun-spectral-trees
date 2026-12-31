module

public import HeunSpectralTrees.Periods.Operator
public import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# End values of the exact differential

At a point over infinity the product zy has a limit that is a kth root of
unity. The bracket in the exact differential has that same limit. The two
oriented end values give the inhomogeneous constant after normalization.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Bornology
open scoped Topology

theorem bracket_end {ι : Type*} {l : Filter ι} {k : ℕ} {Q : ℂ[X]} {t b : ℂ}
    {z y : ι → ℂ} (hb : b ^ k = 1)
    (hz : Tendsto z l (cobounded ℂ))
    (hy : Tendsto (fun i => z i * y i) l (𝓝 b))
    (he : ∀ᶠ i in l, Q.eval (z i) * y i ^ k = z i - t) :
    Tendsto (fun i => Q.eval (z i) * y i / (z i - t) ^ k) l (𝓝 b) := by
  have hu : Tendsto (fun i => (z i - t) * y i) l (𝓝 b) := by
    have h := hy.mul ((tendsto_const_nhds (x := (1 : ℂ))).sub
      ((tendsto_const_nhds (x := t)).mul (tendsto_inv₀_cobounded.comp hz)))
    rw [mul_zero, sub_zero, mul_one] at h
    refine h.congr' ?_
    filter_upwards [hz.eventually_ne_cobounded 0] with i hi
    simp only [Function.comp_apply]
    field_simp
  have hd := hu.div (hu.pow k) (by rw [hb]; exact one_ne_zero)
  rw [hb, div_one] at hd
  refine hd.congr' ?_
  filter_upwards [he, hz.eventually_ne_cobounded t] with i hi ht
  have ht' := sub_ne_zero.mpr ht
  have hy' : y i ^ k ≠ 0 := by
    intro h
    rw [h, mul_zero] at hi
    exact ht' hi.symm
  rw [Pi.div_apply, mul_pow]
  field_simp
  linear_combination -(y i) * hi

/-- Oriented difference between the end over b and the distinguished end
over 1. The parameter F is the integral of the operator on this chain. -/
theorem normalized_end_difference {k : ℕ} (hk : 2 ≤ k) {b F : ℂ}
    (hb : b ≠ 1) (he : -alpha k * F = 1 - b) :
    (k : ℂ)⁻¹ / (1 - b) * F = -1 / ((k : ℂ) - 1) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast show k ≠ 0 by omega
  have hk1 : (k : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast show k ≠ 1 by omega)
  have hb1 : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  unfold alpha at he
  field_simp at he ⊢
  linear_combination -he

end HeunSpectralTrees.Periods

