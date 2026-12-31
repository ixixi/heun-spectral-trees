module

public import HeunSpectralTrees.Geometry.Contract
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniqueness at the singular initial point -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t a : ℂ} {γ δ : ℝ → ℂ}

/-- Solutions with the same leading term cannot split. The coefficient
in the rescaled difference equation tends to a negative real number. -/
theorem IsShortestRay.eq_of_coefficient (hγ : IsShortestRay k Q t γ)
    (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) (ha : a ≠ 0)
    (hX : Tendsto (scaledPosition k t γ) (𝓝[>] 0) (𝓝 a))
    (hY : Tendsto (scaledPosition k t δ) (𝓝[>] 0) (𝓝 a)) :
    γ = δ := by
  obtain ⟨S,hS,he⟩ := continuous_polynomial_slope Q
  let X := scaledPosition k t γ
  let Y := scaledPosition k t δ
  let V := scaledVelocity k γ
  let W := scaledVelocity k δ
  let b := a / (coneExponent k:ℂ)
  let C := fun s => X s * velocitySlope k (V s) (W s)
  let D := fun s => (departureScale k s:ℂ) * S (γ s,δ s)
  let U := fun s => (D s - W s ^ k)/C s
  have hv : Tendsto V (𝓝[>] 0) (𝓝 b) := hγ.scaled_velocity_limit hk hd hQ hm hq hX
  have hw : Tendsto W (𝓝[>] 0) (𝓝 b) := hδ.scaled_velocity_limit hk hd hQ hm hq hY
  have hsl : Continuous (fun p : ℂ × ℂ => velocitySlope k p.1 p.2) := by
    unfold velocitySlope
    fun_prop
  have hc : Tendsto C (𝓝[>] 0) (𝓝 (a * velocitySlope k b b)) :=
    hX.mul (hsl.continuousAt.tendsto.comp (hv.prodMk_nhds hw))
  have hD : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have h := (departureScale_zero hk).mul
      (hS.continuousAt.tendsto.comp (hγ.tendsto_start.prodMk_nhds hδ.tendsto_start))
    rwa [zero_mul] at h
  obtain ⟨hn,hneg⟩ := critical_slope hk ha
  have hU : Tendsto U (𝓝[>] 0) (𝓝 ((0-b^k)/(a * velocitySlope k b b))) :=
    (hD.sub (hw.pow k)).div hc hn
  have hnear : ∀ᶠ u in 𝓝[>] (0:ℝ), γ u - δ u = 0 := by
    apply contract_eq_near (f := fun s => γ s - δ s) (hγ.2.1.sub hδ.2.1)
      (by rw [hγ.1 0 le_rfl,hδ.1 0 le_rfl,sub_self])
    filter_upwards [self_mem_nhdsWithin,hc.eventually_ne hn,
      (Complex.continuous_re.continuousAt.tendsto.comp hU).eventually (gt_mem_nhds hneg)]
      with s hs hs' hneg'
    have hdγ := hγ.differentiableAt hk hd hm hs
    have hdδ := hδ.differentiableAt hk hd hm hs
    refine ⟨hdγ.sub hdδ, U s,hneg',?_⟩
    have hσ : (departureScale k s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (departureScale_pos k hs).ne'
    have hid : X s * V s ^ k - Y s * W s ^ k = (X s - Y s) * D s := by
      unfold X Y V W D
      rw [hγ.scaled_equation hk hd hQ hm hs,hδ.scaled_equation hk hd hQ hm hs,
        he,scaledPosition,scaledPosition,← sub_div,sub_sub_sub_cancel_right,
        ← mul_assoc,div_mul_cancel₀ _ hσ]
    have hdiff : V s - W s = (X s-Y s) * U s := difference_equation hid hs'
    rw [(hdγ.hasDerivAt.fun_sub hdδ.hasDerivAt).deriv]
    unfold X Y V W scaledPosition scaledVelocity at hdiff
    rw [← sub_div,← sub_div,sub_sub_sub_cancel_right,← sub_mul,div_mul_eq_mul_div] at hdiff
    exact (div_left_inj' hσ).mp hdiff
  obtain ⟨s,hs,hs'⟩ := (hnear.and self_mem_nhdsWithin).exists
  exact hγ.eq_of_meeting hδ hk hd hm hs' hs' (sub_eq_zero.mp hs)

end HeunSpectralTrees.Geometry
