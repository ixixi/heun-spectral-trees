module

public import HeunSpectralTrees.Geometry.JointSlope
public import HeunSpectralTrees.Geometry.Terminal
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # The normalized end primitive for moving labelled roots -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology

variable {k : ℕ} {p : Marked k}

theorem eval_reverse_rootPolynomial (ξ : Fin (k+1) → ℂ) (x : ℂ) :
    (rootPolynomial ξ).reverse.eval x = ∏ i, (1-x*ξ i) := by
  by_cases hx : x = 0
  · rw [hx,← coeff_zero_eq_eval_zero,coeff_zero_reverse,(monic_rootPolynomial _).leadingCoeff]
    simp
  let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have hh := eval₂_reverse_mul_pow (RingHom.id ℂ) x⁻¹ (rootPolynomial ξ)
  rw [eval₂_id,eval₂_id,invOf_eq_inv,inv_inv,natDegree_rootPolynomial,
    inv_pow,← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ hx),eval_rootPolynomial] at hh
  rw [hh,← show (∏ _ : Fin (k+1), x) = x^(k+1) by simp,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [sub_mul,inv_mul_cancel₀ hx,mul_comm]

theorem analytic_endFactor (p : Marked k) :
    AnalyticAt ℂ
      (fun q : Marked k × ℂ => endFactor k (rootPolynomial q.1.1) q.1.2 q.2) (p,0) := by
  let x := (p,(0:ℂ))
  have h₁ := (ContinuousLinearMap.fst ℂ (Marked k) ℂ).analyticAt x
  have h₂ := (ContinuousLinearMap.snd ℂ (Marked k) ℂ).analyticAt x
  have h₃ := ((ContinuousLinearMap.fst ℂ (Fin (k+1) → ℂ) ℂ).analyticAt x.1).comp h₁
  have hg : AnalyticAt ℂ
      (fun q : Marked k × ℂ => (rootPolynomial q.1.1).reverse.eval q.2) x := by
    simp_rw [eval_reverse_rootPolynomial]
    apply Finset.analyticAt_fun_prod
    intro i _
    let L : (Fin (k+1) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact analyticAt_const.sub
      (h₂.mul ((L.analyticAt x.1.1).comp (f := fun q : Marked k × ℂ => q.1.1) h₃))
  have hn : (rootPolynomial x.1.1).reverse.eval x.2 = 1 := by
    simp [x,eval_reverse_rootPolynomial]
  have ht := (analyticAt_const (v := (1:ℂ))).sub ((analytic_tip_shift x).mul h₂)
  refine (ht.div hg (hn.trans_ne one_ne_zero)).cpow analyticAt_const ?_
  change (1-p.2*0)/(rootPolynomial p.1).reverse.eval 0 ∈ Complex.slitPlane
  simp [eval_reverse_rootPolynomial,Complex.one_mem_slitPlane]

theorem joint_end_primitive (p : Marked k) :
    ∃ P : Marked k × ℂ → ℂ, (∀ q, P (q,0) = 0) ∧
      ∀ᶠ q in 𝓝 (p,(0:ℂ)), AnalyticAt ℂ P q ∧
        HasDerivAt (fun z => P (q.1,z))
          (dslope (endFactor k (rootPolynomial q.1.1) q.1.2) 0 q.2) q.2 := by
  obtain ⟨P,hP,h₀,h⟩ := regular_primitive (joint_dslope_analytic (analytic_endFactor p))
  exact ⟨P,h₀,hP.eventually_analyticAt.and h⟩

end HeunSpectralTrees.Geometry
