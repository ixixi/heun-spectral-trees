module

public import HeunSpectralTrees.Selection.GlueUnfold

/-!
# Comparison with the model coordinate in either half
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F g : ℂ → ℂ} {U : Set ℂ}

theorem modelMap_power_mul (hk : 2 ≤ k) (hl : 0 < L) (i : Bool) (w : ℂ) :
    modelMap k L i w ^ (k-1) * (-wedgeTip k L)^k = (w - bothTips k L i)^k := by
  have hh : (-wedgeTip k L)^k = (-bothTips k L i)^k := by
    rw [neg_pow,neg_pow (bothTips k L i),bothTips_pow hk]
  rw [modelMap_power hk,hh,← mul_pow,sub_mul,one_mul,mul_neg,
    div_mul_cancel₀ _ (bothTips_ne hk hl i),sub_neg_eq_add,add_comm,sub_eq_add_neg]

theorem Unfolding.model_power (hp : Unfolding k a L U G P)
    (hk : 2 ≤ k) (hl : 0 < L) (hz : z ∈ U) (i : Bool)
    (he : (w-bothTips k L i)^k = (z-a)^(k-1)*G z^k) :
    P z ^ (k-1) = modelMap k L i w ^ (k-1) := by
  have hn : wedgeTip k L ≠ 0 := bothTips_ne hk hl false
  apply mul_right_cancel₀ (pow_ne_zero k (neg_ne_zero.mpr hn))
  rw [hp.power z hz,modelMap_power_mul hk hl,he]

theorem Unfolding.not_zero (hp : Unfolding k a L U G P)
    (hz : z ∈ U) (he : z ≠ a) (hg : G z ≠ 0) (hk : 2 ≤ k) : P z ≠ 0 := by
  intro h
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr he)) (pow_ne_zero _ hg)
    (by rw [← hp.power z hz,h,zero_pow (show k-1 ≠ 0 by omega),zero_mul])

theorem Unfolding.rotate (hp : Unfolding k a L U G P) {b : ℂ}
    (hb : b^(k-1) = 1) (hk : 2 ≤ k) :
    Unfolding k a L U G (fun z ↦ P z / b) := by
  have hn : b ≠ 0 := fun he ↦ zero_ne_one
    (by rwa [he,zero_pow (show k-1 ≠ 0 by omega)] at hb)
  refine ⟨fun z hz ↦ (hp.analytic z hz).div analyticAt_const hn,
    by rw [hp.tip,zero_div],?_,?_⟩
  · rw [deriv_div_const]
    exact div_ne_zero hp.regular hn
  · intro z hz
    rw [div_pow,hb,div_one,hp.power z hz]

end HeunSpectralTrees.Selection
