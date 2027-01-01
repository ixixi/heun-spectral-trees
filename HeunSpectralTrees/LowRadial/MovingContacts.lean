module

public import HeunSpectralTrees.LowRadial.MovingAxes
public import HeunSpectralTrees.LowRadial.Tube

@[expose] public section

/-! # Analytic normalized tips and finite contacts for the physical family -/

namespace HeunSpectralTrees.LowRadial
open Set HeunSpectralTrees.Finite.Low LowContact.Motion
noncomputable section

variable {k : ℕ} {ℓ : Fin (k+1) → ℝ} {x : ℝ → Fin (k+1) → ℂ}
    {g : ℝ → Fin (k+1) → ℝ → ℂ}

theorem MovingAxes.product (h : MovingAxes ℓ x g) (t) (ht : t ∈ unit)
    (j) (s) (hs : s ∈ core) :
    deriv (g t j) s * (MovingAxes.speedWeight ℓ t j / deriv (g t j) s) =
      commonRotation k (lengthScale ℓ t) * phase k (2*(j.val:ℤ)) * ↑((1-t)+t*ℓ j) :=
  mul_div_cancel₀ _ ((h.axes _ ht j).nz s hs)

theorem physical_contacts (h : MovingAxes ℓ x g)
    (hx : ∀ j, x 0 j = Complex.exp (regular k j))
    {u : ℝ → ℝ} (hu : ContinuousOn u unit) (hp : ∀ s ∈ core, 0 < u s)
    (hs : ∀ j, ∀ s ∈ core, g 0 j s = x 0 j * (u s:ℂ)) :
    (∃ Z : Fin (k+1) → ℝ → ℂ, (∀ j, AnalyticOnNhd ℝ (Z j) unit) ∧
      ∀ j, ∀ t ∈ unit, Z j t = x t j) ∧
    {t ∈ unit | ∃ j l, j ≠ l ∧ SameDirection (x t j) (x t l)}.Finite := by
  obtain ⟨arms,he,hl⟩ := h.lift
  have h0 : ∀ j, ‖x 0 j‖ = 1 := by
    intro j
    rw [hx,Complex.norm_exp]
    exact Real.exp_zero
  exact lifted_contacts h.order h.tips h.injective h.nonzero h.first h0 hl u hu hp
    (fun j s ht => (congrFun (he 0 (by simp [unit]) j) s).trans (hs _ _ ht))
    ℓ h.length (fun t ht => ⟨_,h.factor_ne t ht,h.product t ht⟩)

end
end HeunSpectralTrees.LowRadial
