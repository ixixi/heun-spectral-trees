module

public import HeunSpectralTrees.Selection.GlueCauchy
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Complex integration on an affine segment
-/

@[expose] public noncomputable section

open Filter Topology Set Metric MeasureTheory

namespace HeunSpectralTrees.Selection

variable {U : Set ℂ} {x y : ℂ} {g g' : ℂ → ℂ}

def arcLine (x y : ℂ) (s : ℝ) := x + (s:ℂ)*(y-x)

def segmentStep (x y : ℂ) (f : ℂ → ℂ) := ∫ s in Ioc (0:ℝ) 1, (y-x)*f (arcLine x y s)

def segmentPole (x y z : ℂ) := segmentStep x y (fun u ↦ 1/(z-u))

theorem arcLine_compact (x y : ℂ) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem arcLine_continuous (x y : ℂ) : Continuous (arcLine x y) := by
  unfold arcLine
  fun_prop

theorem arcLine_zero (x y : ℂ) : arcLine x y 0 = x := by simp [arcLine]

theorem arcLine_one (x y : ℂ) : arcLine x y 1 = y := by simp [arcLine]

theorem arcLine_mem (x y : ℂ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    arcLine x y s ∈ segment ℝ x y := by
  refine ⟨1-s,s,sub_nonneg.mpr hs.2,hs.1,sub_add_cancel _ _,?_⟩
  simp only [arcLine,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem arcLine_fundamental (h : ∀ z ∈ segment ℝ x y, HasDerivAt g (g' z) z)
    (hc : ContinuousOn g' (segment ℝ x y)) :
    segmentStep x y g' = g y - g x := by
  let f := fun s : ℝ ↦ g (arcLine x y s)
  let d := fun s : ℝ ↦ (y-x)*g' (arcLine x y s)
  have hd : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt f (d s) s := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have hh : HasDerivAt (fun t : ℂ ↦ x + t*(y-x)) (y-x) (s:ℂ) := by
      simpa using ((hasDerivAt_id' (s:ℂ)).mul_const (y-x)).const_add x
    have hw := ((h _ (arcLine_mem x y hs)).comp (h := fun t : ℂ ↦ x + t*(y-x)) (s:ℂ) hh).comp_ofReal
    rw [mul_comm] at hw
    exact hw
  have hi : IntervalIntegrable d volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (hc.comp (arcLine_continuous x y).continuousOn
      (fun _ ht ↦ arcLine_mem x y ht))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  simpa only [f,arcLine_zero,arcLine_one] using! he

end HeunSpectralTrees.Selection
