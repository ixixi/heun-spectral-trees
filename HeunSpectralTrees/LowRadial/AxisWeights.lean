module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import HeunSpectralTrees.LowRadial.Counts
public import HeunSpectralTrees.LowRadial.Segments
public import HeunSpectralTrees.LowRadial.Lengths

@[expose] public section

/-! # The interval data supplied by a real-axis contour -/

namespace HeunSpectralTrees.LowRadial
open MeasureTheory Set Filter Topology HeunSpectralTrees.Finite.Low Finset
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {s : Fin (k+1)} {o : Order}

def positiveWeights (Q : Fin (k+1) → ℂ) (s : Fin (k+1)) (o : Order) :=
  lengths (radius Q s 0) (axisDensity (lineX Q s o.m)) 0 o.plus

def negativeWeights (Q : Fin (k+1) → ℂ) (s : Fin (k+1)) (o : Order) :=
  lengths (radius Q s o.m) (fun t => axisDensity (lineX Q s o.m) (-t)) 0 o.minus

theorem axis_neg_integrable {X : Fin (k+1) → ℝ} (h : AxisData X) :
    Integrable (fun t => axisDensity X (-t)) := h.1.comp_neg

theorem positiveWeights_pos (hr : InOrder Q s o) (h : AxisData (lineX Q s o.m)) (j : ℕ) :
    0 < positiveWeights Q s o j :=
  lengths_pos (increasing_plus hr) h.1 (density_ae (lineX_nonzero _ _ _)).1 j

theorem negativeWeights_pos (hr : InOrder Q s o) (h : AxisData (lineX Q s o.m)) (j : ℕ) :
    0 < negativeWeights Q s o j :=
  lengths_pos (increasing_minus hr) (axis_neg_integrable h) (density_ae (lineX_nonzero _ _ _)).2 j

theorem axis_weight_identity (ho : o.Legal k) (hr : InOrder Q s o)
    (h : AxisData (lineX Q s o.m)) :
    RayIdentity k o.m (positiveWeights Q s o) (negativeWeights Q s o) := by
  have hp := contour_segments (increasing_plus hr) h.1 k 0 1
  have hn := contour_segments (increasing_minus hr) (axis_neg_integrable h) k 1 (-1)
  rw [ho.2.2.1.length_eq,List.length_range] at hp
  rw [ho.2.2.2.length_eq,List.length_range] at hn
  simp only [trace,positive_steps ho,zero_add,mul_one] at hp
  simp only [trace,negative_steps ho,mul_neg_one,← sub_eq_add_neg] at hn
  exact hp.symm.trans (h.2.trans hn)

end
end HeunSpectralTrees.LowRadial
