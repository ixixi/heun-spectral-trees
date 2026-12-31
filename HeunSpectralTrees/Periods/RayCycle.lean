module

public import HeunSpectralTrees.Periods.RelativeCycle
public import HeunSpectralTrees.Periods.BranchSelection
import Mathlib.Tactic.Ring

/-! # Integral regular cycles for differences of the selected germs -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {A B : ℂ → ℂ} {γ δ : ℝ → ℂ}

theorem IntegralBranch.closed_difference (ha : IntegralBranch k Q t γ A)
    (hb : IntegralBranch k Q t δ B) (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 2 ≤ k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    IntegralPeriod k Q t (fun s => (k:ℂ)*(deriv B s - deriv A s)) := by
  have hk' : 0 < k := by omega
  apply ((ha.relative hγ hk' hd hQ hm).sub_cycle (hb.relative hδ hk' hd hQ hm) hk hd).congr
  filter_upwards with s
  rw [neg_sub_neg]

theorem integral_moment_difference (hγ : IsShortestRay k Q t γ)
    (hδ : IsShortestRay k Q t δ) (hk : 2 ≤ k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0) :
    ∃ p, IntegralPeriod k Q t p ∧ p t = rayMoment γ t - rayMoment δ t := by
  obtain ⟨F,hF,_,_,hv,_⟩ := integral_variation hk hd hQ hm ht
  let i : {η // IsShortestRay k Q t η} := ⟨γ,hγ⟩
  let j : {η // IsShortestRay k Q t η} := ⟨δ,hδ⟩
  refine ⟨_,(hF i).closed_difference (hF j) hγ hδ hk hd hQ hm,?_⟩
  have hn : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (show k ≠ 0 by omega)
  rw [(hv i).neg.deriv,(hv j).neg.deriv,mul_sub,mul_neg,mul_neg,
    mul_inv_cancel_left₀ hn,mul_inv_cancel_left₀ hn,neg_sub_neg]

theorem quartic_arm_cycle {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    let Q := (X^4 + C I*X : ℂ[X])
    let t := I*x
    ∃ p, IntegralPeriod 3 Q t p ∧ (p t).im = 0 ∧ (p t).re ≠ 0 := by
  intro Q t
  let P := (X^4-X : ℂ[X])
  have hd : P.natDegree = 3+1 :=
    (natDegree_sub_eq_left_of_natDegree_lt (by simp)).trans (by simp)
  have hp : P.Monic := (monic_X_pow 4).sub_of_left (by simp)
  have h₀ : P.scaleRoots I = Q := quartic_rotation
  have hQ : Q.Monic := by rw [← h₀]; exact (monic_scaleRoots_iff I).mpr hp
  have hd' : Q.natDegree = 3+1 := by rw [← h₀,natDegree_scaleRoots,hd]
  have hm : ∀ z, Q.rootMultiplicity z < 3 := by
    intro z
    rw [← h₀,← mul_inv_cancel_left₀ I_ne_zero z,rootMultiplicity_scaleRoots P
      (show IsLeftRegular I from fun _ _ h => mul_left_cancel₀ I_ne_zero h)]
    exact arm_multiplicity (by decide) rfl hp _
  obtain ⟨ht,γ,δ,hγ,hδ,hn,hi⟩ := quartic_arm_moments hx
  have he := Energy.distinct_rayMoment hγ hδ (by decide) hd' hQ hm ht hn
  obtain ⟨p,hp,hv⟩ := integral_moment_difference hγ hδ (by decide) hd' hQ hm ht
  refine ⟨p,hp,?_⟩
  rw [hv]
  exact ⟨hi,fun h => he (sub_eq_zero.mp (Complex.ext h hi))⟩

end HeunSpectralTrees.Periods
