module

public import HeunSpectralTrees.Finite.HighAcross
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Topology.Piecewise

@[expose] public section

/-! # Pasting two continuous traces and their analytic interiors -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {A B : ℂ → ℂ} {V : Set ℂ} {a : ℝ}

def splice (a : ℝ) (A B : ℂ → ℂ) (z : ℂ) := if z.im ≤ a then A z else B z

theorem splice_lower {z : ℂ} (ha : z.im ≤ a) : splice a A B z = A z := ite_eq_left ha

theorem splice_upper {z : ℂ} (he : z.im = a → A z = B z) (ha : a ≤ z.im) :
    splice a A B z = B z := by
  unfold splice
  split
  · exact he (le_antisymm ‹_› ha)
  rfl

theorem splice_continuous (he : ∀ z ∈ V, z.im = a → A z = B z)
    (hA : ContinuousOn A (V ∩ {z : ℂ | z.im ≤ a}))
    (hB : ContinuousOn B (V ∩ {z : ℂ | a ≤ z.im})) :
    ContinuousOn (splice a A B) V := by
  have hl := isClosed_le continuous_im (continuous_const (y := a))
  have hr := isClosed_le (continuous_const (y := a)) continuous_im
  have ht : closure {z : ℂ | ¬ z.im ≤ a} ⊆ {z : ℂ | a ≤ z.im} :=
    closure_minimal (fun _ h => le_of_not_ge h) hr
  refine ContinuousOn.if (p := fun z : ℂ => z.im ≤ a) ?_
    (hA.mono (inter_subset_inter_right _ hl.closure_eq.subset))
    (hB.mono (inter_subset_inter_right _ ht))
  rintro z ⟨hz,hz'⟩
  rw [frontier_eq_closure_inter_closure] at hz'
  exact he _ hz (le_antisymm (hl.closure_eq.subset hz'.1) (ht hz'.2))

theorem splice_analytic (hV : IsOpen V) (he : ∀ z ∈ V, z.im = a → A z = B z)
    (hA : ContinuousOn A (V ∩ {z : ℂ | z.im ≤ a}))
    (hB : ContinuousOn B (V ∩ {z : ℂ | a ≤ z.im}))
    (dA : ∀ z ∈ V, z.im < a → DifferentiableAt ℂ A z)
    (dB : ∀ z ∈ V, a < z.im → DifferentiableAt ℂ B z) :
    AnalyticOnNhd ℂ (splice a A B) V := by
  apply DifferentiableOn.analyticOnNhd _ hV
  refine across (a := a) hV (splice_continuous he hA hB) ?_
  intro z hz h
  rcases lt_or_gt_of_ne h with h|h
  · apply (dA z hz h).congr_of_eventuallyEq
    filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds h)] with w hw
    exact splice_lower hw.le
  apply (dB z hz h).congr_of_eventuallyEq
  filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds h)] with w hw
  exact ite_eq_right hw.not_ge

end
end HeunSpectralTrees.Finite.High.Strip
