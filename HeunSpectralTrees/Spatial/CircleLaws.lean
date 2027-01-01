module

public import HeunSpectralTrees.Spatial.Circle
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! # Angular conjugation and translation of Fourier indices -/

namespace HeunSpectralTrees.Spatial.Circle

open MeasureTheory Real Set
open scoped ComplexConjugate

noncomputable section

theorem period_pos : 0 < 2*π := by positivity

theorem rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ w in (0:ℝ)..1, f (2*π*w)) = (2*π)⁻¹ • ∫ θ in (0:ℝ)..2*π, f θ := by
  rw [intervalIntegral.integral_comp_mul_left f period_pos.ne',mul_zero,mul_one]

theorem coeff_length (f : ℝ → ℂ) (n : ℤ) : coeff f n =
    (2*π)⁻¹ • ∫ θ in (0:ℝ)..2*π, f θ * Complex.exp (Complex.I*(n:ℂ)*θ) :=
  rescale (fun θ => f θ * Complex.exp (Complex.I*(n:ℂ)*θ))

theorem continuous_regular {f : ℝ → ℂ} (hf : Continuous f) : Regular f := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hM t (Ioc_subset_Icc_self ht))

theorem coeff_shift (f : ℝ → ℂ) (n m : ℤ) :
    coeff (fun θ => Complex.exp (-Complex.I*(m:ℂ)*θ) * f θ) n = coeff f (n-m) := by
  unfold coeff
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [mul_comm (Complex.exp _),mul_assoc,← Complex.exp_add,Int.cast_sub]
  congr 2
  ring

theorem coeff_phase (f : ℝ → ℂ) (n : ℤ) :
    coeff (fun θ => Complex.exp (-Complex.I*θ) * f θ) n = coeff f (n-1) := by
  simpa only [Int.cast_one,mul_one] using coeff_shift f n 1

theorem coeff_conj (f : ℝ → ℂ) (n : ℤ) :
    coeff (fun θ => conj (f θ)) n = conj (coeff f (-n)) := by
  unfold coeff
  rw [← intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [map_mul,← Complex.exp_conj,map_mul,map_mul,Complex.conj_I,Int.cast_neg,map_neg,
    map_intCast,Complex.conj_ofReal,neg_mul_neg]

theorem coeff_real (v : ℝ → ℝ) (n : ℤ) :
    coeff (fun θ => (v θ:ℂ)) (-n) = conj (coeff (fun θ => (v θ:ℂ)) n) := by
  simpa only [Complex.conj_ofReal,neg_neg] using coeff_conj (fun θ => (v θ:ℂ)) (-n)

end
end HeunSpectralTrees.Spatial.Circle
