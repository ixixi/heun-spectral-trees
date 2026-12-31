module

public import HeunSpectralTrees.Periods.SlitPeriod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The finite part of the action in a translated radial chart -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set Complex
open scoped Topology

variable {k : ℕ} {t : ℂ} {M : Multiset ℂ} {x : ℝ}

def slitBranch (k : ℕ) (M : Multiset ℂ) (w : ℂ) := (radialProduct k M w)⁻¹

def slitRegular (k : ℕ) (M : Multiset ℂ) (t : ℂ) (x : ℝ) :=
  (k:ℂ)*(x:ℂ)^k/t * dslope (slitBranch k M) 0 ((1-(x:ℂ)^k)/t)

def slitChange (k : ℕ) (M : Multiset ℂ) (t : ℂ) (x : ℝ) :=
  -(k:ℂ)*(x:ℂ)^k/t^2 * deriv (slitBranch k M) ((1-(x:ℂ)^k)/t)

theorem slitBranch_zero (k : ℕ) (M : Multiset ℂ) : slitBranch k M 0 = 1 := by
  induction M using Multiset.induction_on with
  | empty => simp [slitBranch,radialProduct]
  | cons a s _ => simp [slitBranch,radialProduct]

theorem slitBranch_analytic (k : ℕ) (h : slitChart M t) (hx : x ∈ Icc (0:ℝ) 1) :
    AnalyticAt ℂ (slitBranch k M) ((1-(x:ℂ)^k)/t) := by
  induction M using Multiset.induction_on with
  | empty =>
    have he : slitBranch k 0 = fun _ => 1 := by funext z; simp [slitBranch,radialProduct]
    rw [he]
    exact analyticAt_const
  | cons ξ s ih =>
    have he : slitBranch k (ξ::ₘs) = fun z =>
        (1-z*ξ)^(-(k:ℂ)⁻¹) * slitBranch k s z := by
      funext z
      simp [slitBranch,radialProduct,Complex.cpow_neg,mul_comm]
    rw [he]
    have hp := (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).cpow
      (analyticAt_const (v := -(k:ℂ)⁻¹))
      (slit_step k (h.2 ξ (Multiset.mem_cons_self _ _)) hx)
    exact hp.mul (ih ⟨h.1,fun a ha => h.2 _ (Multiset.mem_cons_of_mem ha)⟩)

theorem slitRegular_eq (k : ℕ) (hn : t ≠ 0) (hu : 1-(x:ℂ)^k ≠ 0) (M : Multiset ℂ) :
    slitRegular k M t x = (k:ℂ)*(x:ℂ)^k/(1-(x:ℂ)^k) *
      (slitBranch k M ((1-(x:ℂ)^k)/t)-1) := by
  rw [slitRegular,dslope_of_ne _ (div_ne_zero hu hn),slope_def_field,
    sub_zero,slitBranch_zero]
  field_simp

theorem slitRegular_derivative (k : ℕ) (h : slitChart M t) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => slitRegular k M s x) (slitChange k M t x) t := by
  have hn := h.1
  by_cases hu : 1-(x:ℂ)^k = 0
  · simp only [slitRegular,slitChange,hu,zero_div,dslope_same]
    apply (((hasDerivAt_const t ((k:ℂ)*(x:ℂ)^k)).fun_div (hasDerivAt_id' t) hn).mul_const _).congr_deriv
    ring
  have hd := (slitBranch_analytic k h hx).differentiableAt.hasDerivAt.comp t
    ((hasDerivAt_const t (1-(x:ℂ)^k)).fun_div (hasDerivAt_id' t) hn)
  apply (((hd.sub_const 1).const_mul ((k:ℂ)*(x:ℂ)^k/(1-(x:ℂ)^k))).congr_deriv
    (show _ = slitChange k M t x from ?_)).congr_of_eventuallyEq
  · filter_upwards [continuousAt_id.eventually_ne hn] with s hs
    exact slitRegular_eq k hs hu M
  simp only [slitChange]
  field_simp
  ring

end HeunSpectralTrees.Periods
