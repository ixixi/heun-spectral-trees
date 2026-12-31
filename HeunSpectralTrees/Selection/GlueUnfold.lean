module

public import HeunSpectralTrees.Selection.GlueNonzero
public import HeunSpectralTrees.Selection.GlueFieldPower
public import HeunSpectralTrees.Selection.GlueModelPower

/-!
# The holomorphic coordinate before normalization at the apex
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z : ℂ} {L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P R F g : ℂ → ℂ} {U : Set ℂ}

structure Unfolding (k : ℕ) (a : ℂ) (L : ℝ) (U : Set ℂ) (G P : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ P U
  tip : P a = 0
  regular : deriv P a ≠ 0
  power : ∀ z ∈ U, P z ^ (k-1) * (-wedgeTip k L)^k = (z-a)^(k-1) * G z ^ k

theorem AdjacentPair.unfolding (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G) :
    ∃ P, Unfolding k a (seamWidth Γ) (pairSector Γ) G P := by
  let d := (-wedgeTip k (seamWidth Γ))^k
  have hn : d ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (bothTips_ne h.order h.width.1.1 false))
  let f := fun z ↦ G z ^ k / d
  have ha : AnalyticOnNhd ℂ f (pairSector Γ) := fun z hz ↦
    ((hd.analytic_G z hz).pow k).div analyticAt_const hn
  have hf (z) (hz : z ∈ pairSector Γ) : f z ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (h.development_nonzero hd z hz)) hn
  have hk : 0 < k-1 := Nat.sub_pos_of_lt h.order
  obtain ⟨R,hR,he⟩ := h.no_holes.exists_root h.open_sector h.connected_sector hd.tip ha hf hk
  refine ⟨fun z ↦ (z-a)*R z,fun z hz ↦
    (analyticAt_id.sub analyticAt_const).mul (hR z hz),by simp,?_,?_⟩
  · have hd' := ((hasDerivAt_id' a).sub_const a).mul
      (hR a hd.tip).differentiableAt.hasDerivAt
    have hr : R a ≠ 0 := fun hh ↦ hf a hd.tip
      (by rw [← he a hd.tip,hh,zero_pow hk.ne'])
    change deriv ((fun x : ℂ ↦ x-a) * R) a ≠ 0
    rw [hd'.deriv]
    simpa using hr
  · intro z hz
    rw [mul_pow,he z hz,mul_assoc]
    exact congrArg ((z-a)^(k-1) * ·) (div_mul_cancel₀ _ hn)

end HeunSpectralTrees.Selection
