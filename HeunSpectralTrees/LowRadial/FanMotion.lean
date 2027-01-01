module

public import HeunSpectralTrees.LowRadial.JointAxes
public import HeunSpectralTrees.LowRadial.MovingContacts

@[expose] public section

/-! # The normalized family obtained from moving fans -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry HeunSpectralTrees.Finite LowContact.Motion
noncomputable section

variable {k : ℕ} {X : ℝ → Fin (k+1) → ℂ} {Γ : ℝ → Fin (k+1) → ℝ → ℂ}
    {d : ∀ t, Cycle (Γ t)} {ℓ : Fin (k+1) → ℝ}

theorem moving_of_fan_of_bound (hℓ : ∀ i, 0 < ℓ i) {B : ℝ} (hB : ∀ t ∈ unit, ‖X t‖ ≤ B)
    (hr : ∀ i, ContinuousOn (fun p : ℝ × ℝ => Γ p.1 i p.2) (unit ×ˢ Ici 0))
    (hf : ∀ t ∈ unit, Fan (X t) (Γ t))
    (hd : ∀ t ∈ unit, PhysicalEquation (X t) (d t))
    (hl : ∀ t ∈ unit, ∃ r : ℝ, ∀ i, lengths (Γ t) i = r * ((1-t)+t*ℓ i)) :
    MovingAxes ℓ (fun t j => (d t).tips j / (d t).tips 0)
      (fun t j s => (d t).axis j s / (d t).tips 0) := by
  have hc (i) : ContinuousOn (fun t => lengths (Γ t) i) unit := by
    have hs := lengthScale_continuous (hf 0 (by simp [unit])).order hℓ
    refine (hs.mul (show ContinuousOn (fun t : ℝ => (1-t)+t*ℓ i) unit by fun_prop)).congr ?_
    intro t ht
    obtain ⟨r,he⟩ := hl t ht
    rw [Pi.mul_apply,lengthScale_eq (hf t ht) hℓ ht he]
    exact he i
  have ha := joint_axes_of_bound hB hr hc hf hd
  have ht : ContinuousOn (fun t => (d t).tips 0) unit :=
    (ha 0).comp (f := fun t => (t,1)) (by fun_prop) (fun t h => ⟨h,by simp [unit]⟩)
  refine ⟨hℓ,fun i => (ha i).div (ht.comp continuous_fst.continuousOn
    (fun _ h => h.1)) (fun _ h => (d _).nonzero (hf _ h.1) 0),?_⟩
  exact fun t h => ⟨X t,Γ t,d t,hf _ h,hd _ h,hl _ h,rfl,rfl⟩

theorem moving_of_fan (hℓ : ∀ i, 0 < ℓ i) (hx : ContinuousOn X unit)
    (hr : ∀ i, ContinuousOn (fun p : ℝ × ℝ => Γ p.1 i p.2) (unit ×ˢ Ici 0))
    (hf : ∀ t ∈ unit, Fan (X t) (Γ t))
    (hd : ∀ t ∈ unit, PhysicalEquation (X t) (d t))
    (hl : ∀ t ∈ unit, ∃ r : ℝ, ∀ i, lengths (Γ t) i = r * ((1-t)+t*ℓ i)) :
    MovingAxes ℓ (fun t j => (d t).tips j / (d t).tips 0)
      (fun t j s => (d t).axis j s / (d t).tips 0) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  exact moving_of_fan_of_bound hℓ hB hr hf hd hl

end
end HeunSpectralTrees.LowRadial
