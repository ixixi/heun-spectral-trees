module

public import HeunSpectralTrees.Geometry.MovingVelocity
public import HeunSpectralTrees.Geometry.RayValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rebasing two holomorphic coordinates with the same derivative power -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k : ℕ} {p : E} {z c : ℂ} {F U : E × ℂ → ℂ}

def fiberRate (F : E × ℂ → ℂ) (q : E × ℂ) := deriv (fun w => F (q.1,w)) q.2

theorem eventual_fiberRate_eq (hk : 0 < k)
    (hF : AnalyticAt ℂ F (p,z)) (hU : AnalyticAt ℂ U (p,z))
    (he : ∀ᶠ q in 𝓝 (p,z), fiberRate F q^k = fiberRate U q^k)
    (hn : fiberRate U (p,z) ≠ 0) (hc : fiberRate F (p,z) = c * fiberRate U (p,z)) :
    ∀ᶠ q in 𝓝 (p,z), fiberRate F q = c * fiberRate U q := by
  have hf : ContinuousAt (fiberRate F) (p,z) := (vertical_analytic hF).continuousAt
  have hu : ContinuousAt (fiberRate U) (p,z) := (vertical_analytic hU).continuousAt
  have ht := (hf.div hu hn).tendsto
  rw [Pi.div_apply,hc,mul_div_cancel_right₀ _ hn] at ht
  filter_upwards [eventually_one_power hk (w := 1) ht,he,hu.eventually_ne hn] with q hq heq hne
  apply (div_eq_iff hne).mp
  exact hq (by rw [Pi.div_apply,div_pow,heq,div_self (pow_ne_zero _ hne)])

theorem analytic_rebase (hk : 0 < k)
    (hF : AnalyticAt ℂ F (p,z)) (hU : AnalyticAt ℂ U (p,z))
    (he : ∀ᶠ q in 𝓝 (p,z), fiberRate F q^k = fiberRate U q^k)
    (hn : fiberRate U (p,z) ≠ 0) (hc : fiberRate F (p,z) = c * fiberRate U (p,z)) :
    ∃ A : E → ℂ, AnalyticAt ℂ A p ∧ ∀ᶠ q in 𝓝 (p,z), F q = A q.1 + c * U q := by
  let A := fun x => F (x,z)-c*U (x,z)
  have hA : AnalyticAt ℂ A p :=
    (hF.comp (f := fun x => (x,z)) (analyticAt_id.prod analyticAt_const)).sub
      (analyticAt_const.mul (hU.comp (f := fun x => (x,z)) (analyticAt_id.prod analyticAt_const)))
  have h := hF.eventually_analyticAt.and (hU.eventually_analyticAt.and
    (eventual_fiberRate_eq hk hF hU he hn hc))
  rw [nhds_prod_eq] at h
  obtain ⟨V,hV,W,hW,hh⟩ := eventually_prod_iff.mp h
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hW
  refine ⟨A,hA,?_⟩
  rw [nhds_prod_eq]
  refine eventually_prod_iff.mpr ⟨V,hV,ball z r,ball_mem_nhds z hr,?_⟩
  intro v hv w hw
  let G := fun y => F (v,y)-c*U (v,y)
  have hd (y) (hy : y ∈ ball z r) : HasDerivAt G 0 y := by
    obtain ⟨hf,hu,hv'⟩ := hh hv (hball y hy)
    have hd' := (analytic_at_slice hf).differentiableAt.hasDerivAt.fun_sub
      ((analytic_at_slice hu).differentiableAt.hasDerivAt.const_mul c)
    unfold fiberRate at hv'
    rw [hv',sub_self] at hd'
    exact hd'
  have eq := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
    (show DifferentiableOn ℂ G (ball z r) from fun y hy =>
      (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv) hw (mem_ball_self hr)
  exact sub_eq_iff_eq_add.mp eq

end HeunSpectralTrees.Geometry
