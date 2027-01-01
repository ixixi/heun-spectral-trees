module

public import HeunSpectralTrees.LowContact.MarkedArc
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! # Substitution on the open part of an axis -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology

open HeunSpectralTrees
namespace Broken

variable {r : ℝ → ℝ}

theorem inside_unit (h₀ : r 0=0) (h₁ : r 1=1) (hi : MapsTo r core core) :
    MapsTo r unit unit := by
  intro x hx
  rcases hx.1.eq_or_lt with e|e
  · rw [← e,h₀];exact left_mem_Icc.mpr zero_le_one
  rcases hx.2.eq_or_lt with e'|e'
  · rw [e',h₁];exact right_mem_Icc.mpr zero_le_one
  exact Ioo_subset_Icc_self (hi ⟨e,e'⟩)

theorem reparametrize (hc : ContinuousOn r unit) (h₀ : r 0=0) (h₁ : r 1=1)
    (hi : MapsTo r core core) {f g : ℝ → ℂ}
    (hf : IntegrableOn f core) (hg : IntegrableOn g core)
    (hf' : ContinuousOn f core)
    (hd : ∀ s ∈ core, ∃ d : ℝ, HasDerivAt r d s ∧ g s = (d:ℂ)*f (r s)) :
    (∫ t in core, g t) = ∫ t in core, f t := by
  let F (x : ℝ) := ∫ t in (0:ℝ)..x, f t
  have hv := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hf
  have hF : ContinuousOn F unit := by
    simpa only [uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' hv left_mem_uIcc
  have hh (s : ℝ) (hs : s ∈ core) : HasDerivAt (F ∘ r) (g s) s := by
    obtain ⟨d,h₁',he⟩ := hd s hs
    have hi' : IntervalIntegrable f volume 0 (r s) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (hi hs).1.le).mpr
        (hf.mono_set (Ioo_subset_Ioo_right (hi hs).2.le))
    have hF' : HasDerivAt F (f (r s)) (r s) :=
      intervalIntegral.integral_hasDerivAt_right hi'
        ⟨core,isOpen_Ioo.mem_nhds (hi hs),hf.aestronglyMeasurable⟩
        (hf'.continuousAt (isOpen_Ioo.mem_nhds (hi hs)))
    rw [he,← Complex.real_smul]
    exact hF'.scomp _ h₁'
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hF.comp hc (inside_unit h₀ h₁ hi)) hh ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hg)
  rw [Function.comp_apply,Function.comp_apply,h₀,h₁] at he
  simpa only [F,intervalIntegral.integral_same,sub_zero,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] using he

end Broken
end HeunSpectralTrees.LowContact.Motion
