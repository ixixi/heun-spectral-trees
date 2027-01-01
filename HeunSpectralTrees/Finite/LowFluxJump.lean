module

public import HeunSpectralTrees.Finite.LowFlux

@[expose] public section

/-! # One cut changes both the value at the apex and the boundary area -/

namespace HeunSpectralTrees.Finite.Low

open MeasureTheory Set Filter Complex
open scoped ComplexConjugate

noncomputable section

variable {f g : ℝ → ℂ} {k : ℕ} {a : ℝ}

theorem tip_jump (hf : Integrable f) (hg : Integrable g)
    (h₁ : ∀ x < a, g x = (phase k 2)⁻¹*f x) (h₂ : ∀ x > a, g x = f x) :
    tipValue g = tipValue f + increment k * (∫ x in Iic a, f x) := by
  have h := primitive_congr h₂ (le_refl a)
  rw [primitive_Iic hf,primitive_Iic hg,prefix_scale h₁ (le_refl a)] at h
  rw [increment]
  linear_combination h

theorem flux_jump_point (hf : Integrable f) (hg : Integrable g)
    (h₁ : ∀ x < a, g x = (phase k 2)⁻¹*f x) {x : ℝ} (hx : x < a) :
    conj (shorePrimitive g x)*g x = conj (shorePrimitive f x)*f x +
      (-conj (tipValue f)+(phase k 2)⁻¹*conj (tipValue g))*f x := by
  rw [primitive_Iic hf,primitive_Iic hg,prefix_scale h₁ hx.le,h₁ x hx,
    map_add,map_mul,map_inv₀,phase_conj,phase_rev,inv_inv,map_add]
  have hn := phase_ne k 2
  field_simp
  ring

theorem flux_jump (hf : Integrable f) (hg : Integrable g)
    (h₁ : ∀ x < a, g x = (phase k 2)⁻¹*f x) (h₂ : ∀ x > a, g x = f x) :
    shoreFlux g = shoreFlux f +
      (-conj (tipValue f)+(phase k 2)⁻¹*conj (tipValue g))*(∫ x in Iic a, f x) := by
  let c := -conj (tipValue f)+(phase k 2)⁻¹*conj (tipValue g)
  have hl : (∫ x in Iic a, conj (shorePrimitive g x)*g x) =
      (∫ x in Iic a, conj (shorePrimitive f x)*f x) + c * ∫ x in Iic a, f x := by
    rw [← integral_const_mul,← integral_add (flux_integrable hf).integrableOn
      ((hf.const_mul c).integrableOn)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae (volume.ae_ne a)]
      with x hx hx'
    exact flux_jump_point hf hg h₁ (lt_of_le_of_ne hx hx')
  have hr : (∫ x in Ioi a, conj (shorePrimitive g x)*g x) =
      (∫ x in Ioi a, conj (shorePrimitive f x)*f x) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [h₂ x hx,primitive_congr h₂ (mem_Ioi.mp hx).le]
  rw [flux_split hg a,flux_split hf a,hl,hr]
  unfold c
  ring

end
end HeunSpectralTrees.Finite.Low
