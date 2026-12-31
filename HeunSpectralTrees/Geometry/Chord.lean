module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Uniform chord bounds for colliding marked points

The estimate is independent of distances between roots and permits coincidence even
on the chord. A projection outside the chord is clamped to the nearer endpoint.
-/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open MeasureTheory Set Finset

/-- Pointwise part of the chord estimate of §§3 and 5. -/
theorem cluster_amgm {m : ℕ} (hm : 0 < m) (d : Fin m → ℝ)
    (hd : ∀ i, 0 ≤ d i) (a : ℝ) :
    ∏ i, (d i) ^ a ≤ (m : ℝ)⁻¹ * ∑ i, (d i) ^ ((m : ℝ) * a) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin m => (m : ℝ)⁻¹)
    (fun i => (d i) ^ ((m : ℝ) * a)) (fun _ _ => (inv_pos.mpr hm').le)
    (by simp [hm'.ne']) (fun i _ => Real.rpow_nonneg (hd i) _)
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq ?_) h
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_mul (hd i)]
  congr 1
  field_simp

/-- Distance to the projected point gives the singular integrable majorant. -/
theorem projection_bound (z v ξ : ℂ) (hv : ‖v‖ = 1) (x : ℝ) :
    |x - ((ξ - z) / v).re| ≤ ‖z + (x : ℂ) * v - ξ‖ := by
  have hne : v ≠ 0 := by intro he; simp [he] at hv
  have he : (x : ℂ) - (ξ - z) / v = (z + (x : ℂ) * v - ξ) / v := by
    field_simp
    ring
  have h := Complex.abs_re_le_norm ((x : ℂ) - (ξ - z) / v)
  rw [Complex.sub_re, Complex.ofReal_re, he, Complex.norm_div, hv, div_one] at h
  exact h

/-- A positive majorant on the open interval suffices even with a singular endpoint. -/
theorem interval_comparison {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hg : IntervalIntegrable g volume a b) (hle : ∀ x ∈ Ioo a b, f x ≤ g x) :
    IntervalIntegrable f volume a b ∧ (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := by
  have hi : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hg ⊢
    apply Integrable.mono' hg hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change ‖f x‖ ≤ g x
    rw [Real.norm_eq_abs, abs_of_nonneg (hp x)]
    exact hle x hx
  exact ⟨hi, intervalIntegral.integral_mono_on_of_le_Ioo hab hi hg hle⟩

/-- An inverse power integrated on a chord. The marked point need not be on
the chord, or even in the disk whose diameter is being estimated. -/
theorem single_chord_bound (z v ξ : ℂ) (hv : ‖v‖ = 1) {L p : ℝ}
    (hL : 0 ≤ L) (hp : -1 < p) (h0 : p ≤ 0) :
    IntervalIntegrable (fun x : ℝ => ‖z + (x : ℂ) * v - ξ‖ ^ p) volume 0 L ∧
    (∫ x in (0 : ℝ)..L, ‖z + (x : ℂ) * v - ξ‖ ^ p) ≤
      2 * L ^ (p + 1) / (p + 1) := by
  let r := ((ξ - z) / v).re
  let c := max 0 (min r L)
  have hl : 0 ≤ c := le_max_left _ _
  have hr : c ≤ L := max_le hL (min_le_right _ _)
  let f := fun x : ℝ => ‖z + (x : ℂ) * v - ξ‖ ^ p
  have hf : Measurable f := by unfold f; fun_prop
  have hnn (x : ℝ) : 0 ≤ f x := Real.rpow_nonneg (norm_nonneg _) _
  have hi : IntervalIntegrable (fun x => (c - x) ^ p) volume 0 c := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := c) (b := 0) hp).comp_sub_left c
    simpa using h
  have hj : IntervalIntegrable (fun x => (x - c) ^ p) volume c L := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := L-c) hp).comp_sub_right c
    simpa using h
  obtain ⟨hi', hleft⟩ := interval_comparison hl hf hnn hi (by
    intro x hx
    apply Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hx.2) _ h0
    have hcr : c ≤ r := by
      have hp' : 0 < max 0 (min r L) := lt_trans hx.1 hx.2
      have hmr := lt_of_le_of_lt (le_refl (0 : ℝ)) hp'
      have hmr' := (lt_max_iff.mp hmr).resolve_left (lt_irrefl 0)
      exact max_le (hmr'.le.trans (min_le_left _ _)) (min_le_left _ _)
    exact (show c - x ≤ |x - r| by linarith [neg_le_abs (x - r)]).trans
      (projection_bound z v ξ hv x))
  obtain ⟨hj', hright⟩ := interval_comparison hr hf hnn hj (by
    intro x hx
    apply Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hx.1) _ h0
    have hrc : r ≤ c := by
      rcases le_total r L with h | h
      · exact (min_eq_left h).symm.le.trans (le_max_right _ _)
      · have hlc : L ≤ c := (min_eq_right h).symm.le.trans (le_max_right _ _)
        exact False.elim (hx.1.not_ge (hx.2.le.trans hlc))
    exact (show x - c ≤ |x - r| by linarith [le_abs_self (x - r)]).trans
      (projection_bound z v ξ hv x))
  refine ⟨hi'.trans hj', ?_⟩
  change (∫ x in (0 : ℝ)..L, f x) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi' hj']
  refine (add_le_add hleft hright).trans ?_
  have hpos : 0 < p + 1 := by linarith
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ p) c,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ p) c,
    sub_self, sub_zero, integral_rpow (Or.inl hp), integral_rpow (Or.inl hp),
    Real.zero_rpow hpos.ne', sub_zero, sub_zero, ← add_div]
  apply div_le_div_of_nonneg_right _ hpos.le
  rw [two_mul]
  exact add_le_add (Real.rpow_le_rpow hl hr hpos.le)
    (Real.rpow_le_rpow (sub_nonneg.mpr hr) (sub_le_self L hl) hpos.le)

/-- Uniform bound including the clumping case. Taking a chord of length at most
twice the disk radius gives the power `1 - m/k` in the diameter estimate. -/
theorem cluster_chord_bound {m k : ℕ} (hm : 0 < m) (hmk : m < k)
    (ξ : Fin m → ℂ) (z v : ℂ) (hv : ‖v‖ = 1) {L : ℝ} (hL : 0 ≤ L) :
    let a : ℝ := -1 / k
    let p := (m : ℝ) * a
    let f := fun x : ℝ => ∏ i, ‖z + (x : ℂ) * v - ξ i‖ ^ a
    IntervalIntegrable f volume 0 L ∧
      (∫ x in (0 : ℝ)..L, f x) ≤ 2 * L ^ (p + 1) / (p + 1) := by
  intro a p f
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hk := lt_trans hm' hmk'
  have hp : -1 < p := by
    dsimp [p,a]
    rw [← mul_div_assoc, lt_div_iff₀ hk]
    linarith
  have h0 : p ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hm'.le
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hk.le)
  let g := fun (i : Fin m) (x : ℝ) => ‖z + (x : ℂ) * v - ξ i‖ ^ p
  have hg (i : Fin m) : IntervalIntegrable (g i) volume 0 L :=
    (single_chord_bound z v (ξ i) hv hL hp h0).1
  have hi : IntervalIntegrable (fun x => (m : ℝ)⁻¹ * ∑ i, g i x) volume 0 L := by
    apply IntervalIntegrable.const_mul
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum univ (f := g) (fun i _ => hg i)
  have hmbl : Measurable f := by unfold f; fun_prop
  have hf (x : ℝ) : 0 ≤ f x :=
    Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨hint, hl⟩ := interval_comparison hL hmbl hf hi
    (fun x _ => cluster_amgm hm _ (fun i => norm_nonneg _) a)
  refine ⟨hint, hl.trans ?_⟩
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f := g) (fun i _ => hg i)]
  have hb (i : Fin m) : (∫ x in (0 : ℝ)..L, g i x) ≤ 2 * L ^ (p + 1) / (p + 1) :=
    (single_chord_bound z v (ξ i) hv hL hp h0).2
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hb i))
    (inv_nonneg.mpr hm'.le)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hm'.ne']

end HeunSpectralTrees.Geometry
