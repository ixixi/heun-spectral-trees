module

public import HeunSpectralTrees.Periods.Slice
import Mathlib.Analysis.Calculus.MeanValue

/-! # The displacement between two moving endpoints in a regular flat chart -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t z y : ℂ} {U V : ℂ × ℂ → ℂ} {f : ℂ → ℂ}

def dz (U : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ := deriv (fun w => U (p.1,w)) p.2

theorem dz_analytic (h : AnalyticAt ℂ U (t,z)) :
    AnalyticAt ℂ (dz U) (t,z) := by
  have ha : AnalyticAt ℂ (fun p => fderiv ℂ U p (0,1)) (t,z) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0,1):ℂ × ℂ)).analyticAt _).comp (f := fderiv ℂ U) h.fderiv
  apply ha.congr
  filter_upwards [h.eventually_analyticAt] with p hp
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv.symm

structure LiftChart (k : ℕ) (Q : ℂ[X]) (t z y : ℂ) (U : ℂ × ℂ → ℂ) : Prop where
  smooth : AnalyticAt ℂ U (t,z)
  value : dz U (t,z) = y
  cover : ∀ᶠ p in 𝓝 (t,z), dz U p ^ k = (p.2-p.1)/Q.eval p.2

theorem agree_power {α : Type*} {l : Filter α} {f g : α → ℂ}
    (hk : 0 < k) (hy : y ≠ 0) (hf : Tendsto f l (𝓝 y)) (hg : Tendsto g l (𝓝 y))
    (he : ∀ᶠ p in l, f p ^ k = g p ^ k) : f =ᶠ[l] g := by
  have hi := (hasStrictDerivAt_pow k y).eventually_left_inverse
    (mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (pow_ne_zero _ hy))
  filter_upwards [he,hf.eventually hi,hg.eventually hi] with p hp h₁ h₂
  rw [hp] at h₁
  exact h₁.symm.trans h₂

theorem LiftChart.agree (hu : LiftChart k Q t z y U) (hv : LiftChart k Q t z y V)
    (hk : 0 < k) (hy : y ≠ 0) : dz U =ᶠ[𝓝 (t,z)] dz V := by
  have hf := (dz_analytic hu.smooth).continuousAt.tendsto
  have hg := (dz_analytic hv.smooth).continuousAt.tendsto
  rw [hu.value] at hf
  rw [hv.value] at hg
  exact agree_power hk hy hf hg (hu.cover.and hv.cover |>.mono fun _ h => h.1.trans h.2.symm)

theorem LiftChart.displacement (hu : LiftChart k Q t z y U) (hv : LiftChart k Q t z y V)
    (hk : 0 < k) (hy : y ≠ 0) (hf : Tendsto f (𝓝 t) (𝓝 z)) :
    ∀ᶠ s in 𝓝 t, U (s,f s)-U (s,z) = V (s,f s)-V (s,z) := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp
    ((hu.agree hv hk hy).and (hu.smooth.eventually_analyticAt.and hv.smooth.eventually_analyticAt))
  filter_upwards [ball_mem_nhds t hr,hf.eventually (ball_mem_nhds z hr)] with s hs hs'
  have hd (w) (hw : w ∈ ball z r) :
      HasDerivAt (fun x => U (s,x) - V (s,x)) 0 w := by
    obtain ⟨hh,ha,hb⟩ := @he (s,w) (by rw [Prod.dist_eq]; exact max_lt hs hw)
    exact ((analytic_at_slice ha).differentiableAt.hasDerivAt.fun_sub
      (analytic_at_slice hb).differentiableAt.hasDerivAt).congr_deriv (sub_eq_zero.mpr hh)
  have hh := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
    (fun u hh => (hd u hh).differentiableAt.differentiableWithinAt)
    (fun u hh => (hd u hh).deriv) hs' (mem_ball_self hr)
  linear_combination hh

end HeunSpectralTrees.Periods
