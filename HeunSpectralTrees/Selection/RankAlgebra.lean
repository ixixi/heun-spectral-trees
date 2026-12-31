module

public import HeunSpectralTrees.Geometry.Labelled
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Partial fractions for variations of the leading roots
-/

@[expose] public noncomputable section

open Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {z t w : ℂ}

def variationScale (ξ : Fin (k+1) → ℂ) (t w : ℂ) : ℂ :=
  1 - (w-t) * ∑ i, 1 / (w-ξ i)

theorem partial_fraction_variation
    (hz : (rootPolynomial ξ).eval z ≠ 0)
    (hw : (rootPolynomial ξ).eval w ≠ 0) (hzw : z ≠ w) :
    variationScale ξ t z / (z-w) = variationScale ξ t w * (1/(z-w)) +
      ∑ i, (ξ i-t)/(w-ξ i) * (1/(z-ξ i)) := by
  rw [eval_rootPolynomial,Finset.prod_ne_zero_iff] at hz hw
  unfold variationScale
  rw [sub_div,sub_mul 1,one_mul,
    show ∀ a b c : ℂ, a-b+c = a-(b-c) by intros; ring, sub_right_inj]
  simp only [Finset.mul_sum,Finset.sum_div,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hx := hz i hi
  have hy := hw i hi
  have h := sub_ne_zero.mpr hzw
  field_simp
  ring

theorem variation_identity (hk : 0 < k) {v : ℂ} (hv : v ≠ 0)
    (hz : (rootPolynomial ξ).eval z ≠ 0)
    (hw : (rootPolynomial ξ).eval w ≠ 0) (hzw : z ≠ w) :
    (k:ℂ) * (((1 + variationScale ξ t z/(k:ℂ))*(z-w) - (z-t)/v * v) / (z-w)^2) =
      ((k:ℂ)*(t-w)) * (1/(z-w)^2) + variationScale ξ t w * (1/(z-w)) +
        ∑ i, (ξ i-t)/(w-ξ i) * (1/(z-ξ i)) := by
  rw [add_assoc,← partial_fraction_variation hz hw hzw]
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h := sub_ne_zero.mpr hzw
  field_simp
  ring

end HeunSpectralTrees.Selection
