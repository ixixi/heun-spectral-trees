module

public import HeunSpectralTrees.Geometry.AnnularFull
public import HeunSpectralTrees.Geometry.DefectLimit
public import HeunSpectralTrees.Geometry.PositivePatch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normalized defect and the logarithmic coefficient -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {H B : ℂ → ℂ}

theorem power_main_along_positive (hk : 0 < k) (hm : m < k)
    (ha : collisionExponent k m < 1) (hB : AnalyticAt ℂ B 0)
    (he : ∀ᶠ u in 𝓝 (0:ℂ),
      (1-(collisionExponent k m:ℂ))*B u + u*deriv B u = -dslope (binomialRoot k) 0 u) :
    ∀ᶠ M : ℝ in atTop, ↑(∫ x in (1:ℝ)..M, innerRealForm k m x) =
      (↑(M ^ collisionExponent k m):ℂ) *
        ((collisionExponent k m:ℂ)⁻¹ + (M:ℂ)⁻¹*B (M:ℂ)⁻¹) - innerConstant k m := by
  obtain ⟨F,hF,h₀⟩ := inner_primitive hk m
  have h₁ : ∀ᶠ u in 𝓝 (0:ℂ), ∀ z ∈ innerSlit, z⁻¹ = u →
      HasDerivAt (fun z => F z - innerPowerMain (collisionExponent k m) B z) 0 z := by
    filter_upwards [he,hB.eventually_analyticAt] with u hu hbu z hz huz
    subst u
    have hd : HasDerivAt (innerPowerMain (collisionExponent k m) B) (innerForm k m z) z :=
      innerPowerMain_deriv (collisionExponent_pos hk hm) (innerSlit_sub hz) hbu hu
    simpa only [sub_self] using! (hF z hz).fun_sub hd
  obtain ⟨R,hR,c,hc⟩ := far_constant h₁
  have hc' := fun z hz => sub_eq_iff_eq_add'.mp (hc z hz)
  obtain ⟨_,h₂⟩ := power_constant hk hm ha hF h₀ hB hR hc'
  filter_upwards [inner_far_real hR] with M hM
  have hM' := zero_lt_one.trans hM.2
  rw [← inner_positive hF h₀ hM.2,hc' _ hM.1,h₂,innerPowerMain,Complex.ofReal_cpow hM'.le,
    Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hM'.ne'),Complex.cpow_one]
  ring

structure NormalizedAnnulus (k m : ℕ) (H : ℂ → ℂ) (V R : AnnularPair → ℂ) : Prop where
  regular : AnalyticAt ℂ V 0
  residue : AnalyticAt ℂ R 0
  solves : ∀ᶠ p in 𝓝 (0:AnnularPair), SolvesDilation (collisionExponent k m) (annularForm k H) V R p
  power : collisionExponent k m < 1 → (∀ p, R p = 0) ∧
    ∀ᶠ M : ℝ in atTop, initialIntegral k m H M 0 -
      (↑(M^collisionExponent k m):ℂ) * V (0,(M:ℂ)⁻¹) = -H 0 * innerConstant k m
  logarithmic : collisionExponent k m = 1 → ∀ y, R (0,y) = - H 0 / k * y

theorem normalized_annulus (hk : 0 < k) (hm : m < k)
    (hα : collisionExponent k m ≤ 1) (hH : AnalyticAt ℂ H 0) :
    ∃ V R, NormalizedAnnulus k m H V R := by
  have hp := collisionExponent_pos hk hm
  rcases hα.eq_or_lt with he|ha
  · obtain ⟨B,hB,_,hb⟩ := inner_log_correction k
    obtain ⟨V,R,hV,hR,h₀,_,h⟩ := solve_annular (k := k) (r := -(k:ℂ)⁻¹) hp hα hH hB
      (by rw [he]; simp) (by
        rw [he]
        simpa only [Complex.ofReal_one,sub_self,zero_mul,zero_add,← sub_eq_add_neg] using! hb)
    refine ⟨V,R,hV,hR,h,fun hbad => (hbad.ne he).elim,?_⟩
    intro _ y
    rw [(h₀ y).2]
    ring
  · obtain ⟨B,hB,hb⟩ := inner_power_correction k ha
    obtain ⟨V,R,hV,hR,h₀,hz,h⟩ := solve_annular (k := k) (r := 0) hp hα hH hB
      (mul_zero _) (by simpa only [add_zero] using! hb)
    refine ⟨V,R,hV,hR,h,?_,fun he => (ha.ne he).elim⟩
    intro _
    refine ⟨hz ha,?_⟩
    filter_upwards [power_main_along_positive hk hm ha hB hb] with M hM
    rw [initialIntegral_zero,hM,(h₀ _).1]
    ring

end HeunSpectralTrees.Geometry
