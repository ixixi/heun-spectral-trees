module

public import HeunSpectralTrees.Spatial.Averages
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! # Scalar derivatives of the mean kernel, with length in turns -/

namespace HeunSpectralTrees.Spatial

open Set MeasureTheory Filter Topology Real

noncomputable section

theorem compact_deriv {F G : ℝ → ℝ → ℝ}
    (hc : ∀ x, Continuous (F x)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ x t, HasDerivAt (fun u => F u t) (G x t) x) (x : ℝ) :
    HasDerivAt (fun u => ∫ t in (0:ℝ)..1, F u t) (∫ t in (0:ℝ)..1, G x t) x := by
  let s := Icc (x-1) (x+1)
  have hs : s ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC⟩ := ((show IsCompact s from isCompact_Icc).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hg.continuousOn
  have hm : Continuous (G x) := hg.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (F x) (volume.restrict (Ioc 0 1)) := (hc x).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  have hb : ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) 1)), ∀ y ∈ s, ‖G y t‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    exact hC (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => C) hs (Eventually.of_forall fun y => (hc y).aestronglyMeasurable)
    hi hm.aestronglyMeasurable hb (integrable_const C)
    (ae_of_all _ fun t y _ => hd y t)).2

def turnK (x : ℝ) := kernel (2*π*x)
def turnD (x : ℝ) := 2*π^2*(1-2*x)*Real.cos (2*π*x)
def turnDD (x : ℝ) :=
  4*π^2*(-Real.cos (2*π*x)-π*(1-2*x)*Real.sin (2*π*x))

def mean (x : ℝ) := arcEnergy (2*π*x)

def meanD (x : ℝ) := ∫ t in (0:ℝ)..1, -2*(1-t)*t*turnD (x*t)

def meanDD (x : ℝ) := ∫ t in (0:ℝ)..1, -2*(1-t)*t^2*turnDD (x*t)

theorem turnDeriv (x : ℝ) : HasDerivAt turnK (turnD x) x := by
  have hi := (hasDerivAt_id' x).const_mul (2*π)
  convert ((hi.cos.const_sub 1).add ((hi.const_sub π).mul hi.sin)) using 1 <;> try rfl
  unfold turnD
  ring

theorem turnSecond (x : ℝ) : HasDerivAt turnD (turnDD x) x := by
  have hi := hasDerivAt_id' x
  convert ((((hi.const_mul 2).const_sub 1).const_mul (2*π^2)).mul
    (hi.const_mul (2*π)).cos) using 1 <;> try rfl
  unfold turnDD
  ring

theorem mean_int (x : ℝ) :
    mean x = ∫ t in (0:ℝ)..1, 2*(1-t)*(2-turnK (x*t)) := by
  unfold mean arcEnergy turnK
  simp only [mul_assoc]

theorem meanDeriv (x : ℝ) : HasDerivAt mean (meanD x) x := by
  rw [show mean = fun y => ∫ t in (0:ℝ)..1, 2*(1-t)*(2-turnK (y*t)) from funext mean_int]
  unfold meanD
  refine compact_deriv (F := fun u t => 2*(1-t)*(2-turnK (u*t))) (G := fun u t => -2*(1-t)*t*turnD (u*t)) (fun _ => ?_) ?_ ?_ x
  · unfold turnK kernel
    fun_prop
  · unfold Function.uncurry turnD
    fun_prop
  · intro y t
    convert ((((turnDeriv (y*t)).comp y ((hasDerivAt_id' y).mul_const t)).const_sub
      2).const_mul (2*(1-t))) using 1 <;> try rfl
    ring

theorem meanSecond (x : ℝ) : HasDerivAt meanD (meanDD x) x := by
  unfold meanD meanDD
  refine compact_deriv (F := fun u t => -2*(1-t)*t*turnD (u*t)) (G := fun u t => -2*(1-t)*t^2*turnDD (u*t)) (fun _ => ?_) ?_ ?_ x
  · unfold turnD
    fun_prop
  · unfold Function.uncurry turnDD
    fun_prop
  · intro y t
    convert (((turnSecond (y*t)).comp y ((hasDerivAt_id' y).mul_const t)).const_mul
      (-2*(1-t)*t)) using 1 <;> try rfl
    ring

end
end HeunSpectralTrees.Spatial
