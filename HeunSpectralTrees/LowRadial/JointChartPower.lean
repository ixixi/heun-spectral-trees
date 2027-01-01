module

public import HeunSpectralTrees.LowRadial.ChartJoint
public import HeunSpectralTrees.LowRadial.ChartPower

@[expose] public section

/-! # Removing the apparent singularity at the apex by the second and third powers -/

namespace HeunSpectralTrees.LowRadial
open Set Filter Topology Geometry LowContact.Hull
noncomputable section

variable {k : ℕ} {T : ℂ} {F : ℝ → ℂ → ℂ} {X : ℝ → Fin (k+1) → ℂ}
    {M : ℝ} {D : Set ℝ}

theorem continuous_from_powers {E : Type*} [TopologicalSpace E] {S : Set E} {f : E → ℂ}
    (h₂ : ContinuousOn (fun z => f z ^ 2) S)
    (h₃ : ContinuousOn (fun z => f z ^ 3) S) : ContinuousOn f S := by
  intro z hz
  by_cases h₀ : f z = 0
  · have h := (h₂ z hz).norm.sqrt.tendsto
    rw [ContinuousWithinAt,h₀,tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_pow,Real.sqrt_sq (norm_nonneg _),h₀,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Real.sqrt_zero] using h
  · have he (y) : f y = f y ^ 3 / f y ^ 2 := by
      by_cases hy : f y = 0
      · simp [hy]
      · rw [pow_succ (f y) 2,mul_div_cancel_left₀ _ (pow_ne_zero 2 hy)]
    exact ((h₃ z hz).div (h₂ z hz) (pow_ne_zero _ h₀)).congr
      (g := f) (fun y _ => he y) (he z)

theorem joint_of_equation (hk : 0 < k) (h : 0 < T.im)
    (hc : ∀ t ∈ D, ContinuousOn (F t) (closure (chartRegion T)))
    (hf : ∀ t ∈ D, F t 0 = 0)
    (hd : ∀ t ∈ D, ∀ z ∈ chartRegion T, DifferentiableAt ℂ (F t) z)
    (hM : 0 ≤ M) (hx : ∀ t ∈ D, ∀ i, ‖X t i‖ ≤ M)
    (hb : ∀ t ∈ D, ∀ z ∈ chartRegion T, ‖F t z‖ * ‖deriv (F t) z‖ ^ k ≤
      M^k * ‖(rootPolynomial (X t)).eval (F t z)‖)
    (he : ∀ x ∈ Ioo (0:ℝ) 2, ContinuousOn (fun t => F t x) D) :
    ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (D ×ˢ closure (chartRegion T)) := by
  have H (m : ℕ) (hm : 2 ≤ m) :
      ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2 ^ m) (D ×ˢ closure (chartRegion T)) := by
    refine chart_joint (F := fun t z => F t z ^ m) (C := (m:ℝ)*M*(1+M)^m) h
      (fun t ht => (hc _ ht).pow _) (fun t ht => by rw [hf t ht,zero_pow (by omega)])
      (fun t ht z hz => (hd t ht z hz).pow _) (by positivity)
      (fun t ht z hz => chart_power_bound hk hm hM hM (hx t ht) (hd t ht z hz) (hb t ht z hz))
      (fun x hx => (he _ hx).pow _)
  exact continuous_from_powers (H 2 le_rfl) (H 3 (by decide))

end
end HeunSpectralTrees.LowRadial
