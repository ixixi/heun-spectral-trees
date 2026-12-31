module

public import HeunSpectralTrees.Periods.EndArc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A continuous remainder after subtracting the logarithmic singularity -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {w s t : ℂ} {Q : ℂ[X]} {x : ℝ}

theorem endRegular_continuous (hk : 0 < k) (hr : endRegion k Q t w) (hs : s ∈ closedBall t 1) :
    ContinuousOn (endRegular k Q w s) (Icc 0 1) := by
  intro x hx
  have h := hr x hx
  have ha := endFactor_analytic hk h.1 (h.2 s hs)
  have hh : ContinuousAt (dslope (endFactor k Q s) 0) (x*w) := by
    by_cases e : (x:ℂ)*w = 0
    · rw [e] at ha ⊢
      exact continuousAt_dslope_same.mpr ha.differentiableAt
    rw [continuousAt_dslope_of_ne e]
    exact ha.continuousAt
  exact (continuousAt_const.mul (hh.comp' (f := fun x : ℝ => (x:ℂ)*w)
    (by fun_prop))).continuousWithinAt

theorem endRegular_eq (hQ : Q.Monic) (hw : w ≠ 0) (s : ℂ) (hx : 0 < x) :
    endRegular k Q w s x = (endFactor k Q s (x*w)-1)/x := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [endRegular,dslope_of_ne _ (mul_ne_zero hn hw),slope_def_field,
    sub_zero,endFactor_zero k hQ]
  field_simp

theorem endRegular_derivative (hQ : Q.Monic) (hr : endRegion k Q t w) (hw : w ≠ 0)
    (hs : s ∈ closedBall t 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => endRegular k Q w u x) (endChange k Q w s x) s := by
  have h₀ := (hr x (Ioo_subset_Icc_self hx)).2 s hs
  have h₁ := Complex.slitPlane_ne_zero h₀
  have hn := Complex.ofReal_ne_zero.mpr hx.1.ne'
  simp_rw [endRegular_eq hQ hw _ hx.1]
  have hd := (((hasDerivAt_id' s).mul_const ((x:ℂ)*w)).const_sub 1).cpow_const
    (c := (k:ℂ)⁻¹) h₀
  apply (((hd.div_const (rootFactor k Q (x*w))).sub_const 1).div_const (x:ℂ)).congr_deriv
  simp only [endChange,endFactor,Complex.cpow_sub _ _ h₁,Complex.cpow_one]
  by_cases e : rootFactor k Q (x*w) = 0
  · simp [e]
  field_simp

theorem endChange_continuous (hk : 0 < k) (hr : endRegion k Q t w) :
    ContinuousOn (Function.uncurry (endChange k Q w)) (closedBall t 1 ×ˢ Icc (0:ℝ) 1) := by
  intro p hp
  have h₀ := (hr p.2 hp.2).2 _ hp.1
  have h₁ := Complex.slitPlane_ne_zero h₀
  have hn := (hr p.2 hp.2).1
  have hu : ContinuousAt (fun q : ℂ × ℝ => 1-q.1*(q.2*w)) p := by fun_prop
  have hf := (rootFactor_analytic k hn.1).continuousAt.comp'
    (f := fun q : ℂ × ℝ => (q.2:ℂ)*w) (by fun_prop : ContinuousAt _ p)
  exact ((continuousAt_const.mul ((hu.cpow continuousAt_const h₀).div hf
    (hn.nonzero hk))).div hu h₁).continuousWithinAt

end HeunSpectralTrees.Periods
