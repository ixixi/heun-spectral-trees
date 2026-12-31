module

public import HeunSpectralTrees.Geometry.ConeChart
public import HeunSpectralTrees.Geometry.Labelled
public import HeunSpectralTrees.Geometry.Vertical
import Mathlib.Tactic.FieldSimp

/-! # Joint coordinates at a moving mark off the root divisor -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {a : ℂ}

abbrev Marked (k : ℕ) := (Fin (k+1) → ℂ) × ℂ

theorem analytic_eval_marked (q : Marked k × ℂ) :
    AnalyticAt ℂ (fun q : Marked k × ℂ => (rootPolynomial q.1.1).eval q.2) q := by
  simp_rw [eval_rootPolynomial]
  apply Finset.analyticAt_fun_prod
  intro i _
  have h₁ := (ContinuousLinearMap.fst ℂ (Marked k) ℂ).analyticAt q
  have h₂ := ((ContinuousLinearMap.fst ℂ (Fin (k+1) → ℂ) ℂ).analyticAt q.1).comp h₁
  let L : (Fin (k+1) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  exact ((ContinuousLinearMap.snd ℂ (Marked k) ℂ).analyticAt q).sub
    ((L.analyticAt q.1.1).comp (f := fun q : Marked k × ℂ => q.1.1) h₂)

theorem analytic_tip_shift (q : Marked k × ℂ) :
    AnalyticAt ℂ (fun q : Marked k × ℂ => q.1.2) q :=
  ((ContinuousLinearMap.snd ℂ (Fin (k+1) → ℂ) ℂ).analyticAt q.1).comp
    ((ContinuousLinearMap.fst ℂ (Marked k) ℂ).analyticAt q)

def tipCoordinate (R : Marked k × ℂ → ℂ) (q : Marked k × ℂ) : ℂ :=
  (q.2-q.1.2) * R q

theorem analytic_tipCoordinate {R : Marked k × ℂ → ℂ} {q : Marked k × ℂ}
    (hr : AnalyticAt ℂ R q) : AnalyticAt ℂ (tipCoordinate R) q :=
  (((ContinuousLinearMap.snd ℂ (Marked k) ℂ).analyticAt q).sub (analytic_tip_shift q)).mul hr

theorem joint_tip_coordinate (hk : 0 < k) (hq : (rootPolynomial ξ).eval a ≠ 0) :
    ∃ R : Marked k × ℂ → ℂ, AnalyticAt ℂ R ((ξ,a),a) ∧ R ((ξ,a),a) ≠ 0 ∧
      ∀ᶠ q in 𝓝 ((ξ,a),a), (coneExponent k:ℂ)^k * tipCoordinate R q *
        deriv (fun z => tipCoordinate R (q.1,z)) q.2 ^ k =
          (q.2-q.1.2) / (rootPolynomial q.1.1).eval q.2 := by
  let P := fun q : Marked k × ℂ => (rootPolynomial q.1.1).eval (q.2+q.1.2)
  let p := ((ξ,a),(0:ℂ))
  have hp : AnalyticAt ℂ P p := by
    have hfst := (ContinuousLinearMap.fst ℂ (Marked k) ℂ).analyticAt p
    have hsnd := (ContinuousLinearMap.snd ℂ (Marked k) ℂ).analyticAt p
    exact (analytic_eval_marked (p.1,p.2+p.1.2)).comp
      (f := fun q : Marked k × ℂ => (q.1,q.2+q.1.2)) (hfst.prod (hsnd.add (analytic_tip_shift p)))
  have hn : P p ≠ 0 := by simpa [P,p] using hq
  obtain ⟨F,hF,hpow⟩ := analytic_root hk (hp.inv hn) (inv_ne_zero hn)
  have hf : F p ≠ 0 := by
    intro he
    have hh : F p ^ k = (P p)⁻¹ := hpow.self_of_nhds
    rw [he,zero_pow hk.ne'] at hh
    exact (inv_ne_zero hn) hh.symm
  obtain ⟨A,hA,ha,h⟩ := cone_factor hk hF hf
  let l := fun q : Marked k × ℂ => (q.1,q.2-q.1.2)
  have hl : AnalyticAt ℂ l ((ξ,a),a) :=
    ((ContinuousLinearMap.fst ℂ (Marked k) ℂ).analyticAt _).prod
      (((ContinuousLinearMap.snd ℂ (Marked k) ℂ).analyticAt _).sub (analytic_tip_shift _))
  have hl₀ : l ((ξ,a),a) = p := by simp [l,p]
  have ht := hl.continuousAt.tendsto
  rw [hl₀] at ht
  refine ⟨A ∘ l,(show AnalyticAt ℂ A (l ((ξ,a),a)) by rwa [hl₀]).comp hl,
    by rwa [Function.comp_apply,hl₀],?_⟩
  filter_upwards [ht.eventually h,ht.eventually hpow,ht.eventually hA.eventually_analyticAt]
    with q he hpow' hA'
  let B := fun w : ℂ => w*A (q.1,w)
  have hd : DifferentiableAt ℂ B (l q).2 :=
    differentiableAt_id.mul (analytic_at_slice hA').differentiableAt
  have hder : deriv (fun z => tipCoordinate (A ∘ l) (q.1,z)) q.2 = deriv B (l q).2 := by
    have hh := hd.hasDerivAt.comp (h := fun z : ℂ => z-q.1.2) q.2
      ((hasDerivAt_id' q.2).sub_const q.1.2)
    rw [mul_one] at hh
    exact hh.deriv
  rw [hder]
  change F (l q)^k = (P (l q))⁻¹ at hpow'
  rw [hpow'] at he
  have hP : P (l q) = (rootPolynomial q.1.1).eval q.2 := by simp [P,l]
  rw [hP,← div_eq_mul_inv] at he
  exact he

end HeunSpectralTrees.Geometry
