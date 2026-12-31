module
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Subtraction of a simple pole by two divided differences -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set Filter
open scoped Topology


def regularPart (A : ℂ → ℂ) (p : ℂ) := dslope (fun z => (dslope A p z)⁻¹) p

variable {A : ℂ → ℂ} {p : ℂ} {U : Set ℂ}

theorem extension (hp : U ∈ 𝓝 p) (hc : ContinuousOn A (closure U)) (hd : DifferentiableOn ℂ A U)
    (hn : deriv A p ≠ 0) (hi : ∀ z ∈ closure U, z ≠ p → A z ≠ A p) :
    ContinuousOn (regularPart A p) (closure U) ∧ DifferentiableOn ℂ (regularPart A p) U := by
  have hh := mem_of_superset hp (subset_closure (s := U))
  have he : ∀ z ∈ closure U, dslope A p z ≠ 0 := by
    intro z hz
    rcases eq_or_ne z p with h|h
    · rw [h,dslope_same];exact hn
    rw [dslope_of_ne _ h,slope_def_field]
    exact div_ne_zero (sub_ne_zero.mpr (hi _ hz h)) (sub_ne_zero.mpr h)
  have h₁ := (continuousOn_dslope hh).mpr ⟨hc,hd.differentiableAt hp⟩
  have h₂ := (Complex.differentiableOn_dslope hp).mpr hd
  have h₃ : DifferentiableOn ℂ (fun z => (dslope A p z)⁻¹) U :=
    h₂.inv fun z hz => he z (subset_closure hz)
  exact ⟨(continuousOn_dslope hh).mpr ⟨h₁.inv₀ he,h₃.differentiableAt hp⟩,
    (Complex.differentiableOn_dslope hp).mpr h₃⟩

theorem pole_identity {z : ℂ} (h : z ≠ p) :
    (A p-A z)⁻¹ = -regularPart A p z + (-(deriv A p)⁻¹)*(z-p)⁻¹ := by
  rw [regularPart,dslope_of_ne _ h,slope_def_field,dslope_of_ne _ h,slope_def_field,dslope_same,
    inv_div,← neg_sub (A z),inv_neg,sub_div,div_right_comm,div_self (sub_ne_zero.mpr h),one_div]
  simp only [div_eq_mul_inv]
  ring

end HeunSpectralTrees.LowContact.Hull
