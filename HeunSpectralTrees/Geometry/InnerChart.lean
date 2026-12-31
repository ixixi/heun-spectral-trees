module

public import HeunSpectralTrees.Geometry.JointCone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common cone chart for all rescalings at the moving mark -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


def innerPolynomial (m : ℕ) (P : Polynomial ℂ) (ξ b w : ℂ) :=
  w^m * P.eval (ξ+b*w) / P.eval ξ

theorem innerPolynomial_zero (m : ℕ) (hp : P.eval ξ ≠ 0) (w : ℂ) :
    innerPolynomial m P ξ 0 w = w^m := by
  rw [innerPolynomial,zero_mul,add_zero,mul_div_cancel_right₀ _ hp]

def innerChart (R : ℂ × ℂ → ℂ) (q : ℂ × ℂ) : ℂ := (q.2-1) * R q

theorem inner_chart (hk : 0 < k) (m : ℕ) (hp : P.eval ξ ≠ 0) :
    ∃ R G : ℂ × ℂ → ℂ, AnalyticAt ℂ R (0,1) ∧ R (0,1) ≠ 0 ∧
      ∀ᶠ q in 𝓝 ((0:ℂ),(1:ℂ)), AnalyticAt ℂ (innerChart R) q ∧
        G (q.1,innerChart R q) = q.2 ∧
        (coneExponent k:ℂ)^k * innerChart R q *
          deriv (fun z => innerChart R (q.1,z)) q.2 ^ k =
            (q.2-1) / innerPolynomial m P ξ q.1 q.2 := by
  let H := fun q : ℂ × ℂ => innerPolynomial m P ξ q.1 (q.2+1)
  let p := ((0:ℂ),(0:ℂ))
  have hH : AnalyticAt ℂ H p := by
    have hfst := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p
    have hsnd : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2+1) p :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p).add analyticAt_const
    have ha : AnalyticAt ℂ (fun z => P.eval z) (ξ+p.1*(p.2+1)) :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (Eventually.of_forall P.differentiable)
    exact ((hsnd.pow m).mul (ha.comp (f := fun q : ℂ × ℂ => ξ+q.1*(q.2+1))
      (analyticAt_const.add (hfst.mul hsnd)))).div analyticAt_const hp
  have hn : H p ≠ 0 := by simp [H,p,innerPolynomial_zero m hp]
  obtain ⟨F,hF,hpow⟩ := analytic_root hk (hH.inv hn) (inv_ne_zero hn)
  have hf : F p ≠ 0 := by
    intro he
    have hh : F p ^ k = (H p)⁻¹ := hpow.self_of_nhds
    rw [he,zero_pow hk.ne'] at hh
    exact (inv_ne_zero hn) hh.symm
  obtain ⟨A,hA,ha,h⟩ := cone_factor hk hF hf
  let l := fun q : ℂ × ℂ => (q.1,q.2-1)
  have hl : AnalyticAt ℂ l (0,1) :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).prod
      (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).sub analyticAt_const)
  have hl₀ : l (0,1) = p := by simp [l,p]
  have ht := hl.continuousAt.tendsto
  rw [hl₀] at ht
  let R := A ∘ l
  have hR : AnalyticAt ℂ R (0,1) := (show AnalyticAt ℂ A (l (0,1)) by rwa [hl₀]).comp hl
  have hnR : R (0,1) ≠ 0 := by unfold R; rwa [Function.comp_apply,hl₀]
  have hU : AnalyticAt ℂ (innerChart R) (0,1) :=
    (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).sub analyticAt_const).mul hR
  have hnU : deriv (fun z => innerChart R (0,z)) 1 ≠ 0 := by
    have hder := (((hasDerivAt_id' (1:ℂ)).sub_const 1).fun_mul
      (analytic_at_slice hR).differentiableAt.hasDerivAt).deriv
    unfold innerChart
    simpa only [hder,one_mul,sub_self,zero_mul,add_zero] using hnR
  obtain ⟨G,_,_,hG,_⟩ := analytic_chart_inverse hU hnU
  refine ⟨R,G,hR,hnR,?_⟩
  filter_upwards [ht.eventually h,ht.eventually hpow,ht.eventually hA.eventually_analyticAt,
    hU.eventually_analyticAt,hG] with q he hpow' hA' hu hg
  refine ⟨hu,hg,?_⟩
  let B := fun w : ℂ => w*A (q.1,w)
  have hd : DifferentiableAt ℂ B (l q).2 :=
    differentiableAt_id.mul (analytic_at_slice hA').differentiableAt
  have hder : deriv (fun z => innerChart R (q.1,z)) q.2 = deriv B (l q).2 := by
    have hh := hd.hasDerivAt.comp (h := fun z : ℂ => z-1) q.2 ((hasDerivAt_id' q.2).sub_const 1)
    rw [mul_one] at hh
    exact hh.deriv
  rw [hder]
  change F (l q)^k = (H (l q))⁻¹ at hpow'
  rw [hpow'] at he
  have hH' : H (l q) = innerPolynomial m P ξ q.1 q.2 := by simp [H,l]
  rw [hH',← div_eq_mul_inv] at he
  exact he

end HeunSpectralTrees.Geometry
