module

public import HeunSpectralTrees.LowContact.TripleProjection

@[expose] public section

/-! # Projection signs before and after changing the cyclic weights -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {Q : Pole → ℂ} {i : Pole}

theorem three_signs (hQ : Good Q) (hg : ∀ j, LowRadial.gap Q j < π)
    (h : LowRadial.gap Q i = 0) (h' : LowRadial.gap Q (i+1) = 0) :
    ∃ P : ℂ, 0 < (radialVector Q 0 i * P).re ∧
      (radialVector Q 0 (i+1) * P).im < 0 ∧ (radialVector Q 0 (i+1+1) * P).re < 0 := by
  obtain ⟨T,hT⟩ := radial_projection hQ hg h h'
  obtain ⟨a,ha,ea⟩ := tiedBase h
  obtain ⟨b,hb,eb⟩ := tiedBase h'
  let P := -(T / weightedBase Q (i+1+1))
  have hc : weightedBase Q (i+1+1) * P = -T := by
    unfold P;rw [mul_neg,mul_div_cancel₀ _ (weightedBase_ne _ _)]
  have he : weightedBase Q (i+1) * P = (b:ℂ) * Complex.I * -T := by rw [eb,mul_assoc,hc]
  have hg' := hT _ (.inr (.inr rfl))
  refine ⟨P,project_vector (hT _ (.inl rfl)) (mul_pos ha hb) ?_,?_,?_⟩
  · rw [ea,mul_assoc,he,Complex.ofReal_mul]
    linear_combination -((a:ℂ)*b*T)*Complex.I_sq
  · have h₁ : weightedBase Q (i+1) * (Complex.I*P) = (b:ℂ)*T := by
      rw [mul_left_comm,he]
      linear_combination -((b:ℂ)*T)*Complex.I_sq
    have h₂ := project_vector (hT _ (.inr (.inl rfl))) hb h₁
    rw [mul_left_comm,Complex.I_mul_re] at h₂
    exact neg_pos.mp h₂
  have h₁ : weightedBase Q (i+1+1) * (-P) = ((1:ℝ):ℂ)*T := by
    rw [mul_neg,hc,neg_neg,Complex.ofReal_one,one_mul]
  have h₂ := project_vector hg' zero_lt_one h₁
  rwa [mul_neg,Complex.neg_re,neg_pos] at h₂

end Broken
end HeunSpectralTrees.LowContact.Motion
