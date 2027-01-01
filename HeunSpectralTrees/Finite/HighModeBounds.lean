module

public import HeunSpectralTrees.Finite.HighArea
public import HeunSpectralTrees.Finite.HighVariance
public import HeunSpectralTrees.Finite.HighLowModes

@[expose] public section

/-! # The low-mode estimates on a moving sector surface -/

namespace HeunSpectralTrees.Finite.High.Slice

open Real Spatial.Circle Modes

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {f d : ℝ → ℂ} (h : Slice f d)

include h in
theorem coupling {v : ℝ → ℝ} (hv : Continuous v) (i : ℤ) :
    HasSum (interaction (coeff f) (spectrum v) i) (coupled v d i) := by
  obtain ⟨s,hs⟩ := h.finite
  exact product_coeff h.continuous h.periodic h.regular s hs hv i

include h in
theorem mean_bound (v : Trace x j l) (t : ℝ) :
    ‖coupled (v.v t) d 0‖ ≤ (x.mass.profile t).sigma*
      √(8/13*signed f d+64/39*energy f d) := by
  have hc := (v.transport t).cont
  exact mean_term h.area_sum h.energy_sum (spectrum_neg _) (variance _ hc)
    (Profile.sigma_nonneg _) (Velocity.bounds x v t).2 (h.coupling hc 0)

def residual (v : ℝ → ℝ) (f d : ℝ → ℂ) :=
  coupled v d 1-(-Complex.I*(Phase.velocityMean v:ℂ)*coeff f 1)

include h in
theorem first_bound (v : Trace x j l) (t : ℝ) :
    ‖residual (v.v t) f d‖ ≤ (x.mass.profile t).sigma*√(energy f d) := by
  have hc := (v.transport t).cont
  have he := first_term h.energy_sum (spectrum_neg _) (variance _ hc)
    (Profile.sigma_nonneg _) (Velocity.bounds x v t).2 (h.coupling hc 1)
  rw [spectrum_zero] at he
  exact he

end
end HeunSpectralTrees.Finite.High.Slice
