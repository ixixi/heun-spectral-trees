module

public import HeunSpectralTrees.Finite.HighModes
public import HeunSpectralTrees.Spatial.CircleExpansion
public import HeunSpectralTrees.Spatial.CircleProduct

@[expose] public section

/-! # The area and dissipation from the actual angular trace -/

namespace HeunSpectralTrees.Finite.High

open Real Set Spatial Spatial.Circle
open scoped ComplexConjugate

noncomputable section

structure Slice (f d : ℝ → ℂ) : Prop where
  continuous : Continuous f
  periodic : Function.Periodic f (2*π)
  regular : Circle.Regular d
  finite : ∃ s : Finset ℝ, ∀ θ ∈ Ioo 0 (2*π), θ ∉ s → HasDerivAt f (d θ) θ

namespace Slice

variable {f d : ℝ → ℂ} (h : Slice f d)

def signed (f d : ℝ → ℂ) :=
  (∫ w in (0:ℝ)..1, conj (d (2*π*w))*f (2*π*w)).im

def energy (f d : ℝ → ℂ) := (∫ w in (0:ℝ)..1, ‖d (2*π*w)‖^2)-signed f d

def coupled (v : ℝ → ℝ) (d : ℝ → ℂ) (j : ℤ) :=
  Circle.coeff (fun θ => (v θ:ℂ)*d θ) j

include h in
theorem derivative (n : ℤ) : Circle.coeff d n = -Complex.I*(n:ℂ)*Circle.coeff f n := by
  obtain ⟨s,hs⟩ := h.finite
  exact coeff_derivative h.continuous h.periodic h.regular s hs n

include h in
theorem angular_series (θ : ℝ) : HasSum
    (fun n : ℤ => Circle.coeff f n*Complex.exp (-Complex.I*(n:ℂ)*(θ:ℂ))) (f θ) := by
  obtain ⟨s,hs⟩ := h.finite
  exact expansion h.continuous h.periodic h.regular s hs θ

include h in
theorem area_sum : HasSum (Modes.area (Circle.coeff f)) (signed f d) := by
  have hs := Complex.hasSum_im (parseval h.regular (continuous_regular h.continuous))
  refine hs.congr_fun fun n => ?_
  rw [h.derivative]
  have he (z : ℂ) : (conj (-Complex.I*(n:ℂ)*z)*z).im = (n:ℝ)*‖z‖^2 := by
    simp [Complex.normSq_apply,← Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.mul_im]
    ring
  exact (he _).symm

include h in
theorem energy_sum : HasSum (fourierEnergy (Circle.coeff f)) (energy f d) := by
  refine ((parseval_sq h.regular).sub h.area_sum).congr_fun fun n => ?_
  rw [h.derivative]
  simp only [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_intCast, mul_pow,sq_abs,
    Modes.area,fourierEnergy,penalty]
  ring

include h in
theorem nonneg : 0 ≤ energy f d :=
  h.energy_sum.tsum_eq ▸ tsum_nonneg (energy_nonneg (Circle.coeff f))

end Slice
end
end HeunSpectralTrees.Finite.High
