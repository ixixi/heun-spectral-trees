module

public import HeunSpectralTrees.Geometry.Transport
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # A nonsingular derivative at departure -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ} {s : ℝ}

/-- The velocity is differentiable on the open ray, by straightness
in a holomorphic coordinate. -/
theorem IsShortestRay.acceleration (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) :
    DifferentiableAt ℝ (deriv γ) s := by
  obtain ⟨ht,hq⟩ := hγ.regular hk hd hm hs
  obtain ⟨P,_,hP⟩ := regular_coordinate hk ht hq
  have hflat := hP.mono (fun _ h => h.1)
  obtain ⟨v,hv,hline⟩ := hγ.local_line hk hd hm hs hflat
  have hvel := line_velocity hγ.2.1 hflat hline
  have ha : AnalyticAt ℂ P (γ s) := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hflat.mono fun _ hx => by obtain ⟨_,_,d,hd,_⟩ := hx; exact hd.differentiableAt)
  have hdP : DifferentiableAt ℝ (fun u => deriv P (γ u)) s :=
    (ha.deriv.differentiableAt.hasDerivAt.comp s
      (hγ.differentiableAt hk hd hm hs).hasDerivAt).differentiableAt
  have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hn : deriv P (γ s) ≠ 0 := left_ne_zero_of_mul
    (hvel.self_of_nhds.2.trans_ne hv₀)
  apply ((differentiableAt_const v).div hdP hn).congr_of_eventuallyEq
  filter_upwards [hvel] with u hu
  exact (eq_div_iff (left_ne_zero_of_mul (hu.2.trans_ne hv₀))).mpr
    ((mul_comm _ _).trans hu.2)

/-- The inverse logarithmic derivative of the displacement. -/
def departureRatio (t : ℂ) (γ : ℝ → ℂ) (s : ℝ) : ℂ := (γ s - t) / deriv γ s

theorem IsShortestRay.velocity_ne_zero (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) :
    deriv γ s ≠ 0 := by
  have h := hγ.arclength hk hd hQ hm hs
  intro hzero
  rw [hzero,zero_pow hk.ne',mul_zero] at h
  exact (hγ.regular hk hd hm hs).2 h.symm

theorem IsShortestRay.ratio_pow (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) :
    departureRatio t γ s ^ k = (γ s-t) ^ (k+1) / Q.eval (γ s) := by
  rw [departureRatio,div_pow,pow_succ',← hγ.arclength hk hd hQ hm hs,
    mul_div_mul_left _ _ (sub_ne_zero.mpr (hγ.regular hk hd hm hs).1)]

theorem ratio_deriv_formula {x v a q : ℂ} (hk : 0 < k) (hx : x ≠ 0) (hv : v ≠ 0)
    (he : v * v ^ k + x * ((k:ℂ) * v ^ (k-1) * a) = q * v) :
    (v*v - x*a) / v^2 = 1 + (1 - x*q / (x*v^k)) / (k:ℂ) := by
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [mul_div_mul_left _ _ hx]
  have hh : (v*v) * v^k + x * ((k:ℂ) * v^k * a) = q * (v*v) := by
    linear_combination v * he + x * (k:ℂ) * a * (pow_sub_one_mul hk.ne' v).symm
  field_simp
  linear_combination -hh

theorem IsShortestRay.ratio_deriv (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) :
    HasDerivAt (departureRatio t γ)
      (1 + (1 - (γ s-t)*deriv (fun z => Q.eval z) (γ s) / Q.eval (γ s)) / (k:ℂ)) s := by
  have hg := (hγ.differentiableAt hk hd hm hs).hasDerivAt
  have ha := (hγ.acceleration hk hd hm hs).hasDerivAt
  have hv := hγ.velocity_ne_zero hk hd hQ hm hs
  have ht := sub_ne_zero.mpr (hγ.regular hk hd hm hs).1
  have h₁ := (hg.sub_const t).mul (ha.fun_pow k)
  have h₂ := ((Q.differentiable (γ s)).hasDerivAt.comp s hg)
  have he := h₁.unique (h₂.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hs] with u hu
    exact hγ.arclength hk hd hQ hm hu))
  have h := (hg.sub_const t).fun_div ha hv
  rw [ratio_deriv_formula hk ht hv he,hγ.arclength hk hd hQ hm hs] at h
  exact h

end HeunSpectralTrees.Geometry
