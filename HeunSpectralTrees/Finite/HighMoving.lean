module

public import HeunSpectralTrees.Finite.HighApex
public import HeunSpectralTrees.Finite.HighWave
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # The moving-mode data from a velocity trace and a bounded field -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Filter Topology Set
open scoped Real

noncomputable section

variable {k : ℕ} {x : Sectors k} {j : Fin (k+1)}

theorem weighted_average_integrable (x : Sectors k) (j : Fin (k+1))
    {a : ℝ → ℝ} (ha : Continuous a) {G : ℝ → ℝ → ℂ}
    (hg : Continuous (Function.uncurry G)) {M : ℝ} (hM : ∀ t y, ‖G t y‖ ≤ M) :
    Integrable (fun t => (x.weight j t:ℂ)*Phase.angularMean (a t) (G t)) := by
  have hf : Continuous (fun p : ℝ × ℝ => G p.1 (2*π*a p.1*p.2)) :=
    hg.comp (show Continuous (fun p : ℝ × ℝ => (p.1,2*π*a p.1*p.2)) by fun_prop)
  have hmean : StronglyMeasurable (fun t => Phase.angularMean (a t) (G t)) := by
    unfold Phase.angularMean
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact hf.stronglyMeasurable.integral_prod_right'
  have hw : Continuous (fun t => (x.weight j t:ℂ)) :=
    Complex.continuous_ofReal.comp (x.weight_cont j)
  refine ((x.weight_int j).mul_const M).mono'
    (hw.stronglyMeasurable.mul hmean).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (x.weight_pos j t).le]
  apply mul_le_mul_of_nonneg_left _ (x.weight_pos j t).le
  unfold Phase.angularMean
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := M) (f := fun y => G t (2*π*a t*y)) (fun _ _ => hM _ _)

def sectorMean (u : Levels x.mass.profile) (j : Fin (k+1))
    {a : ℝ → ℝ} {a₀ a₁ : ℝ}
    (ha : ∀ t, HasDerivAt a (-x.slope j t*a t) t)
    (hb : Tendsto a atBot (𝓝 a₀)) (ht : Tendsto a atTop (𝓝 a₁))
    {G : ℝ → ℝ → ℂ} (hg : Continuous (Function.uncurry G)) {M : ℝ}
    (hM : ∀ t y, ‖G t y‖ ≤ M)
    {v : ℝ → ℝ → ℝ}
    (hv : ∀ t, ∀ y ∈ Icc (0:ℝ) 1, v t (2*π*a t*y) = x.slope j t*(2*π*a t*y)) :
    Angular u j where
  avg t := Phase.angularMean (a t) (G t)
  omega t := average (a t)
  drift t := drift (a t) (u.v₀ t) (v t)
  initial := average a₀
  final := average a₁
  bot := (average_derivative _).continuousAt.tendsto.comp hb
  top := (average_derivative _).continuousAt.tendsto.comp ht
  dω t := moving_derivative _ _ (ha t) (hv t)
  integrable := weighted_average_integrable x j
    (continuous_iff_continuousAt.mpr fun t => (ha t).continuousAt) hg hM

end
end HeunSpectralTrees.Finite.High
