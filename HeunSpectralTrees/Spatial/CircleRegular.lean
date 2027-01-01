module

public import HeunSpectralTrees.Spatial.Circle
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-! # A bounded angular derivative away from finitely many seams is in L² -/

namespace HeunSpectralTrees.Spatial.Circle

open MeasureTheory Real Set

noncomputable section

theorem off_seams (s : Finset ℝ) :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 (2*π)), θ ∈ Ioo (0:ℝ) (2*π) ∧ θ ∉ s := by
  have h : ∀ᵐ θ : ℝ, θ ∉ insert (2*π) s := by
    rw [ae_iff]
    simp only [not_not]
    exact (Finset.finite_toSet (insert (2*π) s)).measure_zero _
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Ioc] with θ hn ht
  rw [Finset.mem_insert,not_or] at hn
  exact ⟨⟨ht.1,ht.2.lt_of_ne hn.1⟩,hn.2⟩

theorem bounded_regular {f d : ℝ → ℂ} (s : Finset ℝ)
    (hd : ∀ θ ∈ Ioo 0 (2*π), θ ∉ s → HasDerivAt f (d θ) θ)
    (M : ℝ) (hb : ∀ θ ∈ Ioo 0 (2*π), θ ∉ s → ‖d θ‖ ≤ M) :
    Regular d := by
  have hm : AEStronglyMeasurable d (volume.restrict (Ioc 0 (2*π))) :=
    (stronglyMeasurable_deriv f).aestronglyMeasurable.congr
      ((off_seams s).mono fun θ h => (hd θ h.1 h.2).deriv)
  exact MemLp.of_bound hm M ((off_seams s).mono fun θ h => hb θ h.1 h.2)

end
end HeunSpectralTrees.Spatial.Circle
