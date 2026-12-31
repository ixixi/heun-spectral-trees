module

public import HeunSpectralTrees.WidthClosure.Perturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The quotient is small on a fixed circle around the collapsing mark -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Metric

variable {k : ℕ} {X : ℕ → Fin (k+1) → ℂ} {Y : Fin (k+1) → ℂ}
  {j : Fin (k+1)} {δ : ℝ}

theorem start_circle (hk : 2 ≤ k) (hX : ∀ n, X n ∈ normalizedTies k)
    (hY : Tendsto X atTop (𝓝 Y)) (hj : ∀ i, i ≠ j → Y i = 0) (hn : Y j ≠ 0)
    (hδ : 0 < δ) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∀ᶠ n in atTop, ∀ γ, RayAt (X n,(0:ℂ)) γ →
      ∀ s, 0 < s → ‖γ s‖ = r → ‖departureRatio 0 γ s‖ ≤ δ := by
  have hp := norm_pos_iff.mpr hn
  let R := max 1 ((2+(δ^k)⁻¹)/‖Y j‖)
  have hr : 1 ≤ R := le_max_left _ _
  have hR : 0 < R := zero_lt_one.trans_le hr
  have h₀ : 2+(δ^k)⁻¹ ≤ R * ‖Y j‖ := (div_le_iff₀ hp).mp (le_max_right _ _)
  have hc : ∀ᶠ Z in 𝓝 Y, ∀ u ∈ sphere (0:ℂ) R, (δ^k)⁻¹ < ‖recipProd Z u‖ := by
    apply (isCompact_sphere (0:ℂ) R).eventually_forall_of_forall_eventually
    intro u hu
    rw [mem_sphere_zero_iff_norm] at hu
    apply (continuous_prod k).norm.continuousAt.eventually
    apply lt_mem_nhds
    change (δ^k)⁻¹ < ‖recipProd Y u‖
    have hf := norm_sub_norm_le (u*Y j) 1
    rw [norm_sub_rev,norm_mul,hu,norm_one] at hf
    rw [exceptional_prod hj]
    linarith
  refine ⟨R⁻¹,⟨inv_pos.mpr hR,inv_le_one_of_one_le₀ hr⟩,?_⟩
  filter_upwards [hY.eventually hc] with n hu γ hγ s hs he
  have ht := hu (γ s)⁻¹ (by rw [mem_sphere_zero_iff_norm,norm_inv,he,inv_inv])
  have hl := congrArg norm (ratio_product hk (hX n) hγ hs)
  rw [norm_mul,norm_pow,norm_one] at hl
  have hp' : 0 < ‖recipProd (X n) (γ s)⁻¹‖ := lt_trans (by positivity) ht
  apply le_of_pow_le_pow_left₀ (show k ≠ 0 by omega) hδ.le
  apply le_of_mul_le_mul_right _ hp'
  rw [hl]
  simpa only [mul_inv_cancel₀ (show δ^k ≠ 0 by positivity)] using
    mul_le_mul_of_nonneg_left ht.le (show 0 ≤ δ^k by positivity)

end HeunSpectralTrees.WidthClosure
