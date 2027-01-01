module

public import HeunSpectralTrees.LowRadial.Axis
public import HeunSpectralTrees.Finite.LowRectangle
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! # The upper half-plane differential at infinity -/

namespace HeunSpectralTrees.Finite.Low

open HeunSpectralTrees.LowRadial Filter Set MeasureTheory Topology

noncomputable section

variable {k : ℕ}

def upperForm (X : Fin (k+1) → ℝ) (z : ℂ) :=
  z ^ (((k:ℝ)⁻¹-1:ℝ) : ℂ) * ∏ j, (1-z/X j) ^ ((-(k:ℝ)⁻¹ : ℝ) : ℂ)

def outerFactor (X : Fin (k+1) → ℝ) :=
  ∏ j, (2*|X j|) ^ ((k:ℝ)⁻¹)

theorem outer_nonneg (X : Fin (k+1) → ℝ) : 0 ≤ outerFactor X :=
  Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by positivity) _

theorem upper_norm (X : Fin (k+1) → ℝ) (z : ℂ) :
    ‖upperForm X z‖ =
      ‖z‖ ^ ((k:ℝ)⁻¹-1) * ∏ j, ‖1-z/X j‖ ^ (-(k:ℝ)⁻¹) := by
  simp only [upperForm,norm_mul,norm_prod,Complex.norm_cpow_real]

theorem axis_norm (X : Fin (k+1) → ℝ) (t : ℝ) :
    ‖upperForm X t‖ = axisDensity X t := by
  simp only [upper_norm,axisDensity,← Complex.ofReal_div,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem upper_tail (hk : 1 < k) (X : Fin (k+1) → ℝ) (hn : ∀ j, X j ≠ 0) :
    ∀ᶠ R in atTop, ∀ z : ℂ, R ≤ ‖z‖ → ‖upperForm X z‖ ≤ outerFactor X/R^2 := by
  have ha : 0 < (k:ℝ)⁻¹ := by positivity
  have ha' : (k:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hk)
  have hx : ∀ᶠ R : ℝ in atTop, ∀ j, 2*|X j| ≤ R :=
    eventually_all.mpr fun j => eventually_ge_atTop _
  filter_upwards [hx,eventually_gt_atTop 0] with R hr hp
  intro z hz
  have h (j : Fin (k+1)) :
      ‖1-z/X j‖ ^ (-(k:ℝ)⁻¹) ≤ R ^ (-(k:ℝ)⁻¹) * (2*|X j|) ^ ((k:ℝ)⁻¹) := by
    have hb : 0 < |X j| := abs_pos.mpr (hn j)
    have ht : R/(2*|X j|) ≤ ‖1-z/X j‖ := by
      rw [norm_sub_rev]
      apply le_trans _ (norm_sub_norm_le _ _)
      rw [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs]
      field_simp
      linarith [hr j]
    apply (Real.rpow_le_rpow_of_nonpos (by positivity) ht (neg_nonpos.mpr ha.le)).trans
    rw [Real.div_rpow hp.le (by positivity),
      Real.rpow_neg (x := 2*|X j|) (by positivity),div_inv_eq_mul]
  rw [upper_norm]
  apply (mul_le_mul (Real.rpow_le_rpow_of_nonpos hp hz (sub_nonpos.mpr ha'.le))
    (Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (fun j _ => h j))
    (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg hp.le _)).trans
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← mul_assoc,
    ← Real.rpow_add hp]
  have h' : (k:ℝ)⁻¹ - 1 + -(k:ℝ)⁻¹ * ((k+1:ℕ):ℝ) = -2 := by
    push_cast
    have : (k:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [h', Real.rpow_neg hp.le, Real.rpow_two, inv_mul_eq_div]
  exact le_rfl

theorem upper_decay (hk : 1 < k) (X : Fin (k+1) → ℝ) (hn : ∀ j, X j ≠ 0) :
    QuadraticDecay (upperForm X) (outerFactor X) :=
  (upper_tail hk X hn).mono fun _ h z _ => h z

end
end HeunSpectralTrees.Finite.Low
