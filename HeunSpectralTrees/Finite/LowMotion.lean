module

public import HeunSpectralTrees.Finite.LowInitial
public import HeunSpectralTrees.Finite.PhysicalRealization

@[expose] public section

/-! # Total turn and physical orientation from the contact tests -/

namespace HeunSpectralTrees.Finite

open LowRadial LowContact.Motion Selection Set MeasureTheory Real

noncomputable section

variable {k : ℕ} {Y : ℝ → Fin (k+1) → ℂ} {ℓ : Fin (k+1) → ℝ}
    {g : ℝ → Fin (k+1) → ℝ → ℂ} {r : ℝ → ℝ}

namespace Low

theorem low_moving (hk : k = 3 ∨ k = 4) (h : MovingAxes ℓ Y g)
    (hx : ∀ j, Y 0 j = Complex.exp (regular k j))
    (hc : ContinuousOn r unit) (hp : ∀ s ∈ core, 0 < r s)
    (hs : ∀ j, ∀ s ∈ core, g 0 j s = Y 0 j * (r s:ℂ))
    (single : SingleContact k) (ret : Returns k) :
    Clockwise (axisValue ℓ g 1) ∧ (∑ i, turns (axisValue ℓ g 1) i = 2*π) := by
  obtain ⟨A,he,hl⟩ := h.lift
  obtain ⟨Q,C,ha⟩ := physical_path hk h he hl hx hc hp hs
  have hd := axis_continuous h he hl ha single ret
  have ho := fun t ht => measured_sign h he hl ha single ret (t := t) ht
  have hh := initial_turns h.order hx hs (ho 0 (left_mem_Icc.mpr zero_le_one))
  exact ⟨ho 1 (right_mem_Icc.mpr zero_le_one),(total_turn hd ho).trans (regular_sum hh)⟩

end Low

namespace Cycle

open Low

variable {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}

theorem last_axes (d : Cycle Γ) (hf : g 1 = fun j s => d.axis j s / d.tips 0) (i : Fin (k+1)) :
    axisValue (lengths Γ) g 1 i = d.tips 0 * d.axisIntegral i := by
  simp only [axisValue,hf,sub_self,one_mul,zero_add,axisIntegral]
  rw [mul_left_comm (d.tips 0)]
  apply congrArg (fun z : ℂ => (lengths Γ i:ℂ) * z)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_Ioo (a := (0:ℝ)) (b := 1)) ?_
  intro s _
  simp [div_eq_mul_inv,mul_comm]

theorem low_turns (d : Cycle Γ) (hf : Fan X Γ) (hk : k = 3 ∨ k = 4)
    (h : MovingAxes (lengths Γ) Y g)
    (hx : ∀ j, Y 0 j = Complex.exp (regular k j))
    (hc : ContinuousOn r unit) (hp : ∀ s ∈ core, 0 < r s)
    (hs : ∀ j, ∀ s ∈ core, g 0 j s = Y 0 j * (r s:ℂ))
    (he : g 1 = fun j s => d.axis j s / d.tips 0)
    (single : SingleContact k) (ret : Returns k) :
    Clockwise d.axisIntegral ∧ (∑ i, turns d.axisIntegral i = 2*π) ∧
      StrictPolygon (fun i => rayMoment (Γ i) 0) := by
  obtain ⟨ho,ht⟩ := low_moving hk h hx hc hp hs single ret
  have hh := d.nonzero hf 0
  have h₁ : Clockwise d.axisIntegral := by
    intro i
    rw [← factor_orientation hh,← d.last_axes he,← d.last_axes he]
    exact ho i
  have h₂ : ∑ i, turns d.axisIntegral i = 2*π := by
    refine Eq.trans (Finset.sum_congr rfl ?_) ht
    intro i _
    rw [turns,turns,d.last_axes he,d.last_axes he,mul_div_mul_left _ _ hh]
  have hk' : (1:ℝ) < k := by exact_mod_cast hf.order
  have hp' := Real.sin_pos_of_pos_of_lt_pi (show 0 < π/k by have := hf.pos; positivity)
    (div_lt_self Real.pi_pos hk')
  exact ⟨h₁,h₂,seam_polygon (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hp'.ne')) (d.moments hf) h₁ h₂⟩

end Cycle
end
end HeunSpectralTrees.Finite
