module

public import HeunSpectralTrees.Geometry.AnnulusMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Solutions vanishing along the vertical axis -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open Real

def SolvesDilation (α : ℝ) (f V R : AnnularPair → ℂ) (p : AnnularPair) : Prop :=
  HasDerivAt (weightedDilation α V p) (f p - R p) 0 ∧
  HasDerivAt (weightedDilation α R p) 0 0

variable {f V R : AnnularPair → ℂ} {p : AnnularPair} {α : ℝ}

theorem SolvesDilation.add {g W S : AnnularPair → ℂ}
    (hf : SolvesDilation α f V R p) (hg : SolvesDilation α g W S p) :
    SolvesDilation α (fun q => f q+g q) (fun q => V q+W q) (fun q => R q+S q) p := by
  unfold SolvesDilation weightedDilation at hf hg ⊢
  constructor
  · simp only [mul_add]
    rw [add_sub_add_comm]
    exact hf.1.fun_add hg.1
  · have h := hf.2.fun_add hg.2
    simpa only [mul_add,add_zero] using! h

theorem SolvesDilation.const_mul (hf : SolvesDilation α f V R p) (c : ℂ) :
    SolvesDilation α (fun q => c*f q) (fun q => c*V q) (fun q => c*R q) p := by
  have he (F : AnnularPair → ℂ) :
      weightedDilation α (fun q => c*F q) p = fun z => c*weightedDilation α F p z :=
    funext fun _ => mul_left_comm _ _ _
  unfold SolvesDilation
  rw [he,he,← mul_sub]
  exact ⟨hf.1.const_mul _,by simpa only [mul_zero] using! hf.2.const_mul c⟩

theorem mean_vertical (h : ∀ y, f (0,y) = 0) (α : ℝ) (y : ℂ) :
    angularMean α f (0,y) = 0 ∧ angularMoment α f (0,y) = 0 := by
  simp [angularMean,angularMoment,angularOrbit,rotatePair,h]

theorem solve_vertical (hf : AnalyticAt ℂ f 0) (h : ∀ y, f (0,y) = 0)
    (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ V R : AnnularPair → ℂ, AnalyticAt ℂ V 0 ∧ AnalyticAt ℂ R 0 ∧
      (∀ y, V (0,y) = 0 ∧ R (0,y) = 0) ∧ (α < 1 → ∀ p, R p = 0) ∧
      ∀ᶠ p in 𝓝 (0:AnnularPair), SolvesDilation α f V R p := by
  rcases hα'.eq_or_lt with he|ha
  · subst α
    obtain ⟨V,hV,h₀,hv⟩ := log_dilation hf
    refine ⟨V,angularMean 1 f,hV,analytic_angularMean hf 1,?_,fun hbad => (lt_irrefl _ hbad).elim,hv⟩
    exact fun y => ⟨h₀ y (mean_vertical h 1 y).2,(mean_vertical h 1 y).1⟩
  · obtain ⟨V,hV,h₀,hv⟩ := power_dilation hf hα ha
    refine ⟨V,fun _ => 0,hV,analyticAt_const,?_,fun _ _ => rfl,?_⟩
    · exact fun y => ⟨h₀ y (mean_vertical h α y).1,rfl⟩
    filter_upwards [hv] with p hp
    refine ⟨by rwa [sub_zero],?_⟩
    unfold weightedDilation
    simp only [mul_zero]
    exact hasDerivAt_const _ _

end HeunSpectralTrees.Geometry
