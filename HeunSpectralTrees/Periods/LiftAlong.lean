module

public import HeunSpectralTrees.Periods.SliceChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Integration in a normalized moving chart along a fixed base arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {r R x : ℝ}
    {V : ℂ × ℂ → ℂ}

theorem liftSpeed_joint (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hx : 0 < x) :
    Tendsto (Function.uncurry (liftSpeed k p.2 γ)) (𝓝 (p.2,x)) (𝓝 (deriv γ x)⁻¹) := by
  have hn := hγ.velocity_ne_zero hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial p.1) hm hx
  have hd := ((hγ.acceleration hk (natDegree_rootPolynomial p.1) hm hx).continuousAt.tendsto.comp
    (continuous_snd.tendsto (p.2,x))).inv₀ hn
  have he := hd.mul ((shiftFactor_joint hγ hk hm hx).cpow
    (tendsto_const_nhds (x := (k:ℂ)⁻¹)) one_mem_slitPlane)
  rw [one_cpow,mul_one] at he
  exact he

theorem LiftChart.along (hγ : RayAt p γ) (hk : 2 ≤ k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hx : 0 < x)
    (h : LiftChart k (rootPolynomial p.1) p.2 (γ x) (deriv γ x)⁻¹ V) :
    ∀ᶠ u : ℂ × ℝ in 𝓝 (p.2,x), HasDerivAt
      (fun r => V (u.1,γ r)) (shiftSpeed k p.2 γ u.1 u.2) u.2 := by
  have hk' : 0 < k := by omega
  have hn := hγ.velocity_ne_zero hk' (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial p.1) hm hx
  have hu : Tendsto (fun u : ℂ × ℝ => (u.1,γ u.2)) (𝓝 (p.2,x)) (𝓝 (p.2,γ x)) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds (hγ.2.1.comp continuous_snd).continuousAt.tendsto
  have hv := (dz_analytic h.smooth).continuousAt.tendsto.comp hu
  rw [h.value] at hv
  have hp : ∀ᶠ u : ℂ × ℝ in 𝓝 (p.2,x), 0 < u.2 :=
    (continuous_snd.tendsto (p.2,x)).eventually (lt_mem_nhds hx)
  have he := agree_power hk' (inv_ne_zero hn) hv (liftSpeed_joint hγ hk' hm hx)
    (by filter_upwards [hp,hu.eventually h.cover] with u hu' hh
        exact hh.trans (liftSpeed_power hγ hk hm hu' _).symm)
  filter_upwards [hp,he,hu.eventually h.smooth.eventually_analyticAt] with u hu' hh ha
  have hd := (analytic_at_slice ha).differentiableAt.hasDerivAt.comp u.2
    (hγ.differentiableAt hk' (natDegree_rootPolynomial p.1) hm hu').hasDerivAt
  apply hd.congr_deriv
  exact (congrArg (· * deriv γ u.2) hh).trans (liftSpeed_eq hγ hk' hm hu' _)

theorem integrated_chart (hγ : RayAt p γ) (hk : 2 ≤ k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hr : 0 < r) (hR : r ≤ R)
    (hu : ∀ x ∈ Icc r R, LiftChart k (rootPolynomial p.1) p.2 (γ x) (deriv γ x)⁻¹ V) :
    ∀ᶠ s in 𝓝 p.2, (∫ x in r..R, shiftSpeed k p.2 γ s x) =
      V (s,γ R)-V (s,γ r) := by
  have h : ∀ᶠ s in 𝓝 p.2, ∀ x ∈ Icc r R, HasDerivAt (fun u => V (s,γ u))
      (shiftSpeed k p.2 γ s x) x :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx =>
      LiftChart.along hγ hk hm (hr.trans_le hx.1) (hu _ hx)
  filter_upwards [h,shiftSpeed_integrable hγ (by omega) hm hr hR] with s hs hi
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => V (s,γ x))
    (by rw [uIcc_of_le hR];exact hs) hi

end HeunSpectralTrees.Periods
