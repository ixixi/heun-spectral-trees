module

public import HeunSpectralTrees.Finite.HighFrames
public import HeunSpectralTrees.Finite.HighMeasured
public import HeunSpectralTrees.Finite.HighChange
public import HeunSpectralTrees.Velocity.Trace

@[expose] public section

/-! # The chart criterion in the original arclength coordinate -/

namespace HeunSpectralTrees.Finite.High

open Real MeasureTheory Set

noncomputable section

variable {k : ℕ} {x : Sectors k}

def seamIntegral (F : Fin (k+1) → ℝ → ℂ) (i : Fin (k+1)) := ∫ s in Ioi 0, F i s

def Charts (x : Sectors k) (F : Fin (k+1) → ℝ → ℂ) (a : ℂ) : Prop :=
  ∀ i : Fin (k+1), ∃ q : Normalized (Velocity.trace x i), ∀ t : ℝ,
    q.u.G t 0 = (↑(exp t):ℂ)*frames k a i*F (i+1) (x.s t) ∧
    q.u.G t (2*π*Phase.width x (i+1) t) =
      (↑(exp t):ℂ)*frames k a i*F (i+1+1) (x.s t) ∧
    q.u.G t (2*π*(1-Phase.width x i t)) =
      (↑(exp t):ℂ)*frames k a i*F i (x.s t)

theorem Charts.measured {F : Fin (k+1) → ℝ → ℂ} {a : ℂ} (h : Charts x F a) :
    Measured x (seamIntegral F) (frames k a) := by
  intro i
  obtain ⟨q,hq⟩ := h i
  refine ⟨Velocity.trace x i,q,?_,?_,?_⟩
  · apply Transported.lineIntegral_eq
    intro t
    simpa only [Trace.right,mul_zero] using (hq t).1
  · apply Transported.lineIntegral_eq
    intro t
    simpa only [Trace.right,zero_add] using (hq t).2.1
  · apply Transported.lineIntegral_eq
    intro t
    simpa only [Trace.left,sub_eq_add_neg] using (hq t).2.2

theorem high_of_charts {r : Fin 6} (hr : (constants r).HasOrder k)
    (hv : Verified r (constants r).initial)
    {F : Fin (k+1) → ℝ → ℂ} {I : Fin (k+1) → ℂ} {a : ℂ}
    (hs : ∀ j, seamIntegral F (j+1)-seamIntegral F j =
      -2*Complex.I*(↑(sin (π/k)) : ℂ)*I j)
    (ha : a ≠ 0) (h : Charts x F a) :
    Clockwise I ∧ (∀ j, 1/100/((k:ℝ)+1) < turns I j) ∧
      (∑ i, turns I i = 2*π) ∧ StrictPolygon (seamIntegral F) :=
  high_of_measured hr hv hs (frames_ne ha) (frames_step a) h.measured

end
end HeunSpectralTrees.Finite.High
