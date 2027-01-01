module

public import HeunSpectralTrees.LowRadial.RealizePath

@[expose] public section

/-! # Restoring the same complex scale at every time, including the given final star -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry Selection HeunSpectralTrees.Finite
open WidthClosure LowContact.Motion
noncomputable section

variable {k : ℕ} {X : ℝ → Fin (k+1) → ℂ} {Γ : ℝ → Fin (k+1) → ℝ → ℂ}
    {d : ∀ t, Cycle (Γ t)} {ℓ : Fin (k+1) → ℝ} {c : ℂ}

theorem motion_at_scale (hk : 2 ≤ k) (hℓ : ∀ i, 0 < ℓ i) (hc : c ≠ 0)
    (hf : ∀ t, Fan (X t) (Γ t)) (hd : ∀ t, PhysicalEquation (X t) (d t))
    (he : ∀ t ∈ unit, ∀ i, terminalCoefficient (Γ t i) = c * pathEnd ℓ t i) :
    MovingAxes ℓ (fun t j => (d t).tips j / (d t).tips 0)
      (fun t j s => (d t).axis j s / (d t).tips 0) := by
  have hnorm (t) (ht : t ∈ unit) :=
    normalize_fan (hf t) (pathEnd_sorted hk hℓ ht) hc (he t ht)
  obtain ⟨B,hB⟩ := normalized_bound hk
  have hb (t) (ht : t ∈ unit) : ‖X t‖ ≤ ‖c‖ * B := by
    have hu := mul_le_mul_of_nonneg_left (hB _ (hnorm t ht).2.1) (norm_nonneg c)
    rwa [← norm_smul,smul_inv_smul₀ hc] at hu
  have hr (t) (ht : t ∈ unit) : Realizes (pathEnd ℓ) t (c⁻¹ • X t) :=
    ⟨(hnorm t ht).2.1,fun i => ⟨_,(hnorm t ht).1.ray i,(hnorm t ht).2.2 i⟩⟩
  refine moving_of_fan_of_bound hℓ hb ?_ (fun t _ => hf t) (fun t _ => hd t)
    (fun t ht => ⟨_,realized_lengths (hf t) hℓ ht (he t ht)⟩)
  intro i
  have hcont := continuous_of_rigidity (X := fun t : unit => c⁻¹ • X t)
    (Γ := fun t : unit => c⁻¹ • Γ t) hk (pathEnd_continuous hk hℓ).domRestrict
    (fun t => pathEnd_sorted hk hℓ t.property) (fun t => hr _ t.property)
    (fun t => (hnorm _ t.property).1) (fun t => (hnorm _ t.property).2.2) i
  let f : (unit ×ˢ Ici (0:ℝ)) → unit × ℝ := fun p => (⟨p.val.1,p.property.1⟩,p.val.2)
  have hg : Continuous f := by unfold f;fun_prop
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  have ht := (show Continuous (fun _ : (unit ×ˢ Ici (0:ℝ)) => c) from continuous_const).smul (hcont.comp hg)
  exact ht.congr (fun p => smul_inv_smul₀ hc (Γ p.val.1 i p.val.2))

end
end HeunSpectralTrees.LowRadial
