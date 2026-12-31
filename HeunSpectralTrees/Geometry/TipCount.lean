module

public import HeunSpectralTrees.Geometry.TipUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The departure labels at all marked points, with cancellation -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k n m : ℕ} {Q P : Polynomial ℂ} {t a : ℂ} {γ : ℝ → ℂ}

theorem tip_direction_pow (hk : 0 < k) (hn : 0 < n)
    (ha : a^n = ((n:ℂ)/k)^k * P.eval t) :
    unitDirection a ^ n = unitDirection (P.eval t) := by
  have hr : 0 < ((n:ℝ)/k)^k := by positivity
  have he : a^n = P.eval t / (↑((((n:ℝ)/k)^k)⁻¹):ℂ) := by
    rw [ha,Complex.ofReal_inv,div_inv_eq_mul,Complex.ofReal_pow,Complex.ofReal_div,
      Complex.ofReal_natCast,Complex.ofReal_natCast,mul_comm]
  rw [show unitDirection a ^ n = unitDirection (a ^ n) by
    rw [unitDirection,unitDirection,div_pow,norm_pow,Complex.ofReal_pow],he,
    unitDirection_div _ (inv_pos.mpr hr)]

theorem IsShortestRay.tip_direction_limits (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (h : Q = (X-C t)^m * P)
    (hp : P.eval t ≠ 0) (hn : m+n=k+1) (hn₀ : 0 < n)
    (ha : a ≠ 0) (hx : Tendsto (tipPosition k n t γ) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun s => unitDirection (γ s-t)) (𝓝[>] 0) (𝓝 (unitDirection a)) ∧
    Tendsto (fun s => unitDirection (deriv γ s)) (𝓝[>] 0) (𝓝 (unitDirection a)) := by
  have hc : 0 < (n:ℝ)/k := by positivity
  have hlim : Tendsto (tipRatio t γ) (𝓝[>] 0) (𝓝 (↑((n:ℝ)/k):ℂ)) := by
    rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
    exact hγ.cancel_ratio_limit hk hd hQ hm h hp hn hn₀
  have hc' := Complex.ofReal_ne_zero.mpr hc.ne'
  have hvel := unitDirection_limit (hx.div hlim hc') (div_ne_zero ha hc')
  rw [unitDirection_div a hc] at hvel
  constructor
  · apply (unitDirection_limit hx ha).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact unitDirection_div _ (Real.rpow_pos_of_pos (show 0 < s from hs) _)
  · apply hvel.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hx' := sub_ne_zero.mpr (hγ.regular hk hd hm hs).1
    have hv := hγ.velocity_ne_zero hk hd hQ hm hs
    have he : tipPosition k n t γ s / tipRatio t γ s =
        deriv γ s * (s:ℂ) / tipScale k n s := by
      unfold tipPosition tipRatio departureRatio
      field_simp
    change unitDirection (tipPosition k n t γ s / tipRatio t γ s) = _
    rw [he,tipScale,unitDirection_div _ (Real.rpow_pos_of_pos (show 0 < s from hs) _),
      show deriv γ s * (s:ℂ) = deriv γ s / (↑(s⁻¹):ℂ) by rw [Complex.ofReal_inv,div_inv_eq_mul],
      unitDirection_div _ (inv_pos.mpr (show 0 < s from hs))]

/-- The labels are distinct even when the moving point coincides with
a multiple root. The index is the original degree minus the multiplicity. -/
theorem cancelled_labels (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (h : Q = (X-C t)^m * P)
    (hp : P.eval t ≠ 0) (hn : m+(n+1)=k+1) :
    ∃ D : {γ // IsShortestRay k Q t γ} → ℂ, Function.Injective D ∧
      ∀ γ, D γ ∈ departureDirections n (P.eval t) ∧
        Tendsto (fun s => unitDirection (γ.val s-t)) (𝓝[>] 0) (𝓝 (D γ)) ∧
        Tendsto (fun s => unitDirection (deriv γ.val s)) (𝓝[>] 0) (𝓝 (D γ)) := by
  choose A ha he hx using fun γ : {γ // IsShortestRay k Q t γ} =>
    γ.property.tip_coefficient hk hd hQ hm h hp hn (Nat.succ_pos _)
  refine ⟨fun γ => unitDirection (A γ),?_,?_⟩
  · intro γ δ hdir
    have heq := unitDirection_inj (ha γ) ((he γ).trans (he δ).symm) hdir
    have hy := hx δ
    rw [← heq] at hy
    exact Subtype.ext (γ.property.eq_of_tip_coefficient δ.property hk hd hQ hm h hp hn
      (Nat.succ_pos _) (he γ) (hx γ) hy)
  · intro γ
    exact ⟨mem_departureDirections.mpr (tip_direction_pow hk (Nat.succ_pos n) (he γ)),
      γ.property.tip_direction_limits hk hd hQ hm h hp hn (Nat.succ_pos n) (ha γ) (hx γ)⟩

theorem all_shortestRay_count (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t : ℂ) :
    Nonempty {γ // IsShortestRay k Q t γ} ∧ Finite {γ // IsShortestRay k Q t γ} ∧
      Nat.card {γ // IsShortestRay k Q t γ} ≤ k+1-Q.rootMultiplicity t := by
  obtain ⟨P,hP,hpP⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ.ne_zero t
  have hp : P.eval t ≠ 0 := fun h => hpP (dvd_iff_isRoot.mpr h)
  have hmt := hm t
  let n := k-Q.rootMultiplicity t
  have he : Q.rootMultiplicity t + (n+1) = k+1 := by unfold n; omega
  obtain ⟨D,hD,hlabel⟩ := cancelled_labels hk hd hQ hm hP hp he
  obtain ⟨γ,hγ,_⟩ := exists_shortestRay hk hd hQ hm t
  rw [show k+1-Q.rootMultiplicity t = n+1 by unfold n; omega]
  exact ⟨⟨γ,hγ⟩,count_by_departure D (fun γ => (hlabel γ).1) hD⟩

end HeunSpectralTrees.Geometry
