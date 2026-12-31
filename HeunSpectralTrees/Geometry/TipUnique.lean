module

public import HeunSpectralTrees.Geometry.TipDifference
public import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniqueness of a ray from a cancelled tip -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k n m : ℕ} {Q P : Polynomial ℂ} {t a : ℂ} {γ δ : ℝ → ℂ}

theorem continuous_tip_difference (hγ : IsShortestRay k Q t γ)
    (hδ : IsShortestRay k Q t δ)
    (hx : Tendsto (tipPosition k n t γ) (𝓝[>] 0) (𝓝 a))
    (hy : Tendsto (tipPosition k n t δ) (𝓝[>] 0) (𝓝 a)) :
    Continuous (fun u => tipPosition k n t γ u - tipPosition k n t δ u) := by
  let f := fun u => tipPosition k n t γ u - tipPosition k n t δ u
  have h (u : ℝ) (hu : u ≤ 0) : f u = 0 := by simp [f,tipPosition,hγ.1 _ hu,hδ.1 _ hu]
  apply continuous_iff_continuousAt.mpr
  intro u
  change ContinuousAt f u
  rcases lt_trichotomy u 0 with hu|rfl|hu
  · apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hu] with s hs
    exact h _ hs.le
  · rw [continuousAt_iff_continuous_left'_right']
    constructor
    · rw [ContinuousWithinAt,h 0 le_rfl]
      exact tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun s hs =>
        (h s (show s < 0 from hs).le).symm)
    · rw [ContinuousWithinAt,h 0 le_rfl]
      have hh := hx.sub hy
      rw [sub_self] at hh
      exact hh
  · have hc := (continuous_tipScale k n).continuousAt (x := u)
    exact ((hγ.2.1.continuousAt.sub continuousAt_const).div hc (tipScale_ne k n hu)).sub
      ((hδ.2.1.continuousAt.sub continuousAt_const).div hc (tipScale_ne k n hu))

/-- The scale-adjusted difference has logarithmic derivative with
strictly negative real part near the initial point. -/
theorem IsShortestRay.eq_of_tip_coefficient (hγ : IsShortestRay k Q t γ)
    (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (h : Q = (X-C t)^m * P)
    (hp : P.eval t ≠ 0) (hn : m+n=k+1) (hn₀ : 0 < n)
    (ha' : a^n = ((n:ℂ)/k)^k * P.eval t)
    (hx : Tendsto (tipPosition k n t γ) (𝓝[>] 0) (𝓝 a))
    (hy : Tendsto (tipPosition k n t δ) (𝓝[>] 0) (𝓝 a)) :
    γ = δ := by
  obtain ⟨S,hS,he⟩ := continuous_polynomial_slope P
  let X := tipPosition k n t γ
  let Y := tipPosition k n t δ
  let R := tipRatio t γ
  let T := tipRatio t δ
  let c := (n:ℂ)/k
  let B := fun s => P.eval (γ s) * velocitySlope k (R s) (T s)
  let D := fun s => tipScale k n s * S (γ s,δ s)
  let A := fun s => (velocitySlope n (X s) (Y s) - T s ^ k * D s) / B s
  let U := fun s => 1/R s - Y s*A s/(R s*T s) - (k:ℂ)/n
  have hr : Tendsto R (𝓝[>] 0) (𝓝 c) := hγ.cancel_ratio_limit hk hd hQ hm h hp hn hn₀
  have ht : Tendsto T (𝓝[>] 0) (𝓝 c) := hδ.cancel_ratio_limit hk hd hQ hm h hp hn hn₀
  have hsl (j : ℕ) : Continuous (fun u : ℂ × ℂ => velocitySlope j u.1 u.2) := by
    unfold velocitySlope
    fun_prop
  have hB : Tendsto B (𝓝[>] 0) (𝓝 (P.eval t * velocitySlope k c c)) :=
    (P.continuous.continuousAt.tendsto.comp hγ.tendsto_start).mul
      ((hsl k).continuousAt.tendsto.comp (hr.prodMk_nhds ht))
  have hD : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have h' := (tipScale_zero hk hn₀).mul
      (hS.continuousAt.tendsto.comp (hγ.tendsto_start.prodMk_nhds hδ.tendsto_start))
    rwa [zero_mul] at h'
  obtain ⟨hb,hu⟩ := tip_critical hk hn₀ hp ha'
  have hc : c ≠ 0 := div_ne_zero (by exact_mod_cast hn₀.ne') (by exact_mod_cast hk.ne')
  have hA : Tendsto A (𝓝[>] 0) (𝓝 ((velocitySlope n a a - c^k * 0) /
      (P.eval t * velocitySlope k c c))) :=
    (((hsl n).continuousAt.tendsto.comp (hx.prodMk_nhds hy)).sub
      ((ht.pow k).mul hD)).div hB hb
  have hU : Tendsto U (𝓝[>] 0) (𝓝 (-1)) := by
    rw [← hu]
    exact (((tendsto_const_nhds.div hr hc).sub
      ((hy.mul hA).div (hr.mul ht) (mul_ne_zero hc hc))).sub_const _)
  have hnear : ∀ᶠ s in 𝓝[>] (0:ℝ), X s - Y s = 0 := by
    apply contract_eq_near (continuous_tip_difference hγ hδ hx hy)
      (by simp [tipPosition,hγ.1 0 le_rfl,hδ.1 0 le_rfl])
    filter_upwards [self_mem_nhdsWithin,hB.eventually_ne hb,hr.eventually_ne hc,
      ht.eventually_ne hc,(Complex.continuous_re.continuousAt.tendsto.comp hU).eventually
        (gt_mem_nhds (show (-1:ℂ).re < 0 by simp))] with s hs hs' hr' ht' hneg
    have hσ := tipScale_ne k n hs
    have hD' : P.eval (γ s)-P.eval (δ s) = (X s-Y s)*D s := by
      unfold X Y D tipPosition
      rw [he,← sub_div,sub_sub_sub_cancel_right,← mul_assoc,div_mul_cancel₀ _ hσ]
    have hdiff : R s-T s = (X s-Y s)*A s := tip_difference
      (hγ.tip_equation hk hd hQ hm h hn hn₀ hs) (hδ.tip_equation hk hd hQ hm h hn hn₀ hs)
      hD' hs'
    have hder := (hγ.tip_position_deriv hk hd hQ hm n hs).fun_sub
      (hδ.tip_position_deriv hk hd hQ hm n hs)
    refine ⟨hder.differentiableAt, U s, hneg,?_⟩
    rw [hder.deriv,← sub_div,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (show 0 < s from hs).ne')]
    exact tip_gradient _ hr' ht' hdiff
  obtain ⟨s,hs,hs'⟩ := (hnear.and self_mem_nhdsWithin).exists
  have heq := sub_eq_zero.mp hs
  unfold X Y tipPosition at heq
  have heq' := (div_left_inj' (tipScale_ne k n hs')).mp heq
  exact hγ.eq_of_meeting hδ hk hd hm hs' hs' (sub_left_inj.mp heq')

end HeunSpectralTrees.Geometry
