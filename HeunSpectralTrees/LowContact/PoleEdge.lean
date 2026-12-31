module
public import HeunSpectralTrees.LowContact.PoleRemoval
public import HeunSpectralTrees.LowContact.BranchLog
public import HeunSpectralTrees.LowContact.Wedge

/-! # Edge integrals after subtracting the pole -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology


variable {p q T a : ℂ} {A : ℂ → ℂ}

def pull (A : ℂ → ℂ) (z w : ℂ) := (z-A w)⁻¹

theorem pole_edge
    (hc : ContinuousOn (regularPart A a) (closure (W T)))
    (hs : ∀ t ∈ time, side p q t ∈ closure (W T))
    (hn : ∀ t ∈ time, side p q t ≠ a) :
    edge (pull A (A a)) p q = -edge (regularPart A a) p q +
      (-(deriv A a)⁻¹)*edge (kernel a) p q := by
  let g t := (q-p)*regularPart A a (side p q t)
  let h t := (q-p)*kernel a (side p q t)
  have hg : ContinuousOn g time := continuousOn_const.mul
    (hc.comp (by unfold side;fun_prop) (show MapsTo (side p q) time _ from hs))
  have hh : ContinuousOn h time := continuousOn_const.mul
    ((show ContinuousOn (fun t => side p q t-a) time by unfold side;fun_prop).inv₀
      (fun t ht => sub_ne_zero.mpr (hn t ht)))
  have i₁ : Integrable g pieceMeasure :=
    (hg.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have i₂ : Integrable h pieceMeasure :=
    (hh.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  change _ = -(∫ t, g t ∂pieceMeasure) + (-(deriv A a)⁻¹)*(∫ t, h t ∂pieceMeasure)
  rw [← integral_neg,← integral_const_mul,← integral_add (show Integrable (fun t => -g t) pieceMeasure from i₁.neg) (i₂.const_mul _)]
  apply integral_congr_ae
  filter_upwards [on_piece] with t ht
  rw [pull,pole_identity (hn t (Ioo_subset_Icc_self ht))]
  unfold g h kernel
  ring

end HeunSpectralTrees.LowContact.Hull
