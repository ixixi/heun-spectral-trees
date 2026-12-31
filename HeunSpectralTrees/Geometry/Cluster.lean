module

public import HeunSpectralTrees.Geometry.Chord
public import HeunSpectralTrees.Geometry.Metric
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # Chord comparison in the moving metric -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Set MeasureTheory

variable {k m : ℕ} {Q : Polynomial ℂ} {P : ℂ → ℂ} {ξ : Fin m → ℂ}

/-- Split off a cluster without requiring its marked points to be distinct. -/
theorem density_factor (k : ℕ) (t z : ℂ)
    (hQ : Q.eval z = P z * ∏ i, (z - ξ i)) :
    density k Q t z =
      (‖z - t‖ ^ (1 / (k : ℝ)) / ‖P z‖ ^ (1 / (k : ℝ))) *
        ∏ i, ‖z - ξ i‖ ^ (-1 / (k : ℝ)) := by
  have hp : 0 ≤ ∏ i, ‖z - ξ i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [density, hQ, norm_div, norm_mul, norm_prod,
    Real.div_rpow (norm_nonneg _) (mul_nonneg (norm_nonneg _) hp),
    Real.mul_rpow (norm_nonneg _) hp,
    Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _), neg_div, Real.rpow_neg hp,
    ← div_eq_mul_inv, div_div]

/-- A chord in any region where the remaining factor is bounded away from
zero has a cost bounded independently of all the distances within the cluster. -/
theorem moving_chord_bound (hm : 0 < m) (hmk : m < k)
    (t z v : ℂ) (hv : ‖v‖ = 1) {L R B : ℝ}
    (hL : 0 ≤ L) (hR : ‖z - t‖ + L ≤ R) (hB : 0 < B)
    (hQ : ∀ w, Q.eval w = P w * ∏ i, (w - ξ i))
    (hP : ∀ w, ‖w - z‖ ≤ L → B ≤ ‖P w‖) :
    distanceTo k Q t z {z + (L : ℂ) * v} ≤
      (R ^ (1 / (k : ℝ)) / B ^ (1 / (k : ℝ))) *
        (2 * L ^ ((m : ℝ) * (-1 / (k : ℝ)) + 1) / ((m : ℝ) * (-1 / (k : ℝ)) + 1)) := by
  let a := 1 / (k : ℝ)
  let C := R ^ a / B ^ a
  let w := fun x : ℝ => z + (x : ℂ) * v
  let f := fun x : ℝ => density k Q t (w x)
  let g := fun x : ℝ => ∏ i, ‖w x - ξ i‖ ^ (-1 / (k : ℝ))
  have hr : 0 ≤ R := (add_nonneg (norm_nonneg _) hL).trans hR
  have ha : 0 ≤ a := by unfold a; positivity
  have hc : 0 ≤ C := div_nonneg (Real.rpow_nonneg hr _) (Real.rpow_nonneg hB.le _)
  have hw : Continuous w := by unfold w; fun_prop
  have hf : Measurable f := by
    have hq : Measurable (fun x => Q.eval (w x)) := (Q.continuous.comp hw).measurable
    unfold f density
    fun_prop
  have hle (x : ℝ) (hx : x ∈ Ioo 0 L) : f x ≤ C * g x := by
    have hd : ‖w x - z‖ ≤ L := by
      simp only [w, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hx.1, hv, mul_one]
      exact hx.2.le
    have ht : ‖w x - t‖ ≤ R := by
      rw [show w x - t = (z - t) + (w x - z) by abel]
      exact (norm_add_le _ _).trans ((add_le_add le_rfl hd).trans hR)
    unfold f
    rw [density_factor k t _ (hQ _)]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ =>
      Real.rpow_nonneg (norm_nonneg _) _)
    exact div_le_div₀ (Real.rpow_nonneg hr _) (Real.rpow_le_rpow (norm_nonneg _) ht ha)
      (Real.rpow_pos_of_pos hB _) (Real.rpow_le_rpow hB.le (hP _ hd) ha)
  obtain ⟨hi, hbound⟩ := cluster_chord_bound hm hmk ξ z v hv hL
  have hi' : IntervalIntegrable (fun x => C * g x) volume 0 L := hi.const_mul C
  obtain ⟨hint, hcomp⟩ := interval_comparison hL hf
    (fun _ => density_nonneg k Q t _) hi' hle
  rw [intervalIntegral.integral_const_mul] at hcomp
  exact (distanceTo_le_chord k Q t z v hv hL hint).trans
    (hcomp.trans (mul_le_mul_of_nonneg_left hbound hc))

end HeunSpectralTrees.Geometry
