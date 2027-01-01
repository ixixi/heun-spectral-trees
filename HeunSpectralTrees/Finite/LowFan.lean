module

public import HeunSpectralTrees.Finite.LowEntrance
public import HeunSpectralTrees.LowContact.TwoContact
public import HeunSpectralTrees.LowRadial.Interpolate
public import HeunSpectralTrees.Selection.GlueRadialStart

@[expose] public section

/-! # Obtaining the full motion, its initial point and its prescribed endpoint -/

namespace HeunSpectralTrees.Finite

open LowRadial LowContact.Motion LowContact.Motion.Broken Selection Transfer Geometry Set
open scoped Real

noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}

theorem Cycle.low_fan (d : Cycle Γ) (h : Fan X Γ) (hd : PhysicalEquation X d)
    (hk : k = 3 ∨ k = 4) (hi : k = 4 → Low.Five.Interior) :
    Clockwise d.axisIntegral ∧ (∑ i, turns d.axisIntegral i = 2*π) ∧
      StrictPolygon (fun i => rayMoment (Γ i) 0) := by
  obtain ⟨Y,Δ,e,hm,hf,he,hl,ht⟩ := interpolate_fan h hd
  obtain ⟨hx,r,hc,hp,hr⟩ := regular_axes hf (e 0) he hl
  obtain ⟨hs,hu⟩ := Low.contact_tests hk (fun _ => single_four) hi
  refine d.low_turns h hk hm hx hc hp ?_ (interpolate_axes ht) hs hu
  intro j s hs'
  rw [hr j s hs',div_mul_eq_mul_div]

theorem low_orientation_of_interior (hk : k = 3 ∨ k = 4) (hi : k = 4 → Low.Five.Interior) :
    FullOrientation k := by
  intro X hX _ Γ hΓ hs
  have hr := regular_simple (by omega : 2 ≤ k) hX
  have hf : Fan X Γ := ⟨by omega,hr.1,hr.2,hΓ,hs⟩
  obtain ⟨d,hd⟩ := hf.physical
  exact (d.low_fan hf hd hk hi).2.2

theorem third_orientation : FullOrientation 3 :=
  low_orientation_of_interior (Or.inl rfl) (fun e => by contradiction)

end
end HeunSpectralTrees.Finite
