module

public import HeunSpectralTrees.Geometry.AnnularJoin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The analytic correction at a crossing between the two scales -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {H : ℂ → ℂ} {V R : AnnularPair → ℂ}

structure MatchedDefect (k m : ℕ) (H : ℂ → ℂ) (D A : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ D 0
  analyticResidual : AnalyticAt ℂ A 0
  power : collisionExponent k m < 1 → D 0 = - H 0 * innerConstant k m ∧ ∀ b, A b = 0
  logarithmic : collisionExponent k m = 1 → A 0 = - H 0 / k

theorem NormalizedAnnulus.matched (hn : NormalizedAnnulus k m H V R)
    (hH : AnalyticAt ℂ H 0) :
    ∀ᶠ M : ℝ in atTop, MatchedDefect k m H
      (movingDefect k m H V R M) (movingResidue (collisionExponent k m) R M) := by
  have ht : Tendsto (fun M : ℝ => ((0:ℂ),(M:ℂ)⁻¹)) atTop (𝓝 (0:AnnularPair)) := by
    apply Tendsto.prodMk_nhds tendsto_const_nhds
    simpa only [Complex.ofReal_inv,Complex.ofReal_zero,Function.comp_def] using!
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hd : ∀ᶠ M : ℝ in atTop, collisionExponent k m < 1 →
      initialIntegral k m H M 0 -
      (↑(M^collisionExponent k m):ℂ) * V (0,(M:ℂ)⁻¹) = -H 0 * innerConstant k m := by
    by_cases h : collisionExponent k m < 1
    · exact (hn.power h).2.mono fun _ hv _ => hv
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  filter_upwards [ht.eventually hn.regular.eventually_analyticAt,
    ht.eventually hn.residue.eventually_analyticAt,hd,eventually_gt_atTop (1:ℝ)]
    with M hV hR hD hM
  let p := fun b : ℂ => (b*(M:ℂ),(M:ℂ)⁻¹)
  have hp : AnalyticAt ℂ p 0 := (analyticAt_id.mul analyticAt_const).prod analyticAt_const
  have hp₀ : p 0 = (0,(M:ℂ)⁻¹) := by simp [p]
  rw [← hp₀] at hV hR
  have h₁ := hV.comp hp
  have h₂ := hR.comp hp
  refine ⟨(initialIntegral_analytic k m hH hM).sub
    (analyticAt_const.mul (h₁.add (analyticAt_const.mul h₂))),
    analyticAt_const.mul h₂,?_,?_⟩
  · intro hα
    constructor
    · rw [movingDefect,zero_mul,(hn.power hα).1,mul_zero,add_zero]
      exact hD hα
    · intro b
      rw [movingResidue,(hn.power hα).1,mul_zero]
  · intro hα
    have hM' := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hM).ne'
    rw [movingResidue,zero_mul,hn.logarithmic hα,hα,Real.rpow_one,mul_left_comm,
      mul_inv_cancel₀ hM',mul_one]

end HeunSpectralTrees.Geometry
