module

public import HeunSpectralTrees.Geometry.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Departure directions and finiteness of the ray family -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t a b : ℂ} {γ δ : ℝ → ℂ}

def unitDirection (z : ℂ) : ℂ := z / (‖z‖:ℂ)

theorem unitDirection_div (z : ℂ) {r : ℝ} (hr : 0 < r) :
    unitDirection (z / (r:ℂ)) = unitDirection z := by
  unfold unitDirection
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,Complex.ofReal_div,
    div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hr.ne')]

theorem unitDirection_limit {f : ℝ → ℂ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 a)) (ha : a ≠ 0) :
    Tendsto (fun s => unitDirection (f s)) (𝓝[>] 0) (𝓝 (unitDirection a)) :=
  hf.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hf.norm)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))

theorem IsShortestRay.direction_limits (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (ha : a ≠ 0) (hX : Tendsto (scaledPosition k t γ) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun s => unitDirection (γ s-t)) (𝓝[>] 0) (𝓝 (unitDirection a)) ∧
    Tendsto (fun s => unitDirection (deriv γ s)) (𝓝[>] 0) (𝓝 (unitDirection a)) := by
  have hv := hγ.scaled_velocity_limit hk hd hQ hm hq hX
  have hvel := unitDirection_limit hv (div_ne_zero ha
    (Complex.ofReal_ne_zero.mpr (coneExponent_pos k).ne'))
  rw [unitDirection_div a (coneExponent_pos k)] at hvel
  constructor
  · apply (unitDirection_limit hX ha).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact unitDirection_div _ (departureScale_pos k hs)
  · apply hvel.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    change unitDirection (deriv γ s * (s:ℂ)/(departureScale k s:ℂ)) = _
    rw [unitDirection_div _ (departureScale_pos k hs'),show deriv γ s * (s:ℂ) =
      deriv γ s / (↑(s⁻¹):ℂ) by rw [Complex.ofReal_inv,div_inv_eq_mul],
      unitDirection_div _ (inv_pos.mpr hs')]

theorem unitDirection_inj (ha : a ≠ 0) (he : a^(k+1) = b^(k+1))
    (h : unitDirection a = unitDirection b) : a = b := by
  have hn : ‖a‖ = ‖b‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _)
    (Nat.succ_ne_zero k)).mp (by rw [← norm_pow,← norm_pow,he])
  unfold unitDirection at h
  rw [← hn] at h
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))).mp h

/-- A single label map encodes the actual rays. It records the limits of both secants and tangents. -/
theorem ray_labels (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) :
    ∃ D : {γ // IsShortestRay k Q t γ} → ℂ, Function.Injective D ∧
      ∀ γ, D γ ∈ departureDirections k (Q.eval t) ∧
        Tendsto (fun s => unitDirection (γ.val s-t)) (𝓝[>] 0) (𝓝 (D γ)) ∧
        Tendsto (fun s => unitDirection (deriv γ.val s)) (𝓝[>] 0) (𝓝 (D γ)) := by
  choose A ha he hX using fun γ : {γ // IsShortestRay k Q t γ} =>
    γ.property.departure_coefficient hk hd hQ hm hq
  refine ⟨fun γ => unitDirection (A γ),?_,?_⟩
  · intro γ δ h
    have heq := unitDirection_inj (ha γ) ((he γ).trans (he δ).symm) h
    have hy := hX δ
    rw [← heq] at hy
    exact Subtype.ext
      (γ.property.eq_of_coefficient δ.property hk hd hQ hm hq (ha γ) (hX γ) hy)
  · intro γ
    have h := γ.property.direction_limits hk hd hQ hm hq (ha γ) (hX γ)
    exact ⟨γ.property.departure hk hd hQ hm hq h.1 h.2,h⟩

/-- The family of shortest rays is nonempty and has size at most k+1
whenever the moving mark is away from the roots. -/
theorem shortestRay_count (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) :
    Nonempty {γ // IsShortestRay k Q t γ} ∧ Finite {γ // IsShortestRay k Q t γ} ∧
      Nat.card {γ // IsShortestRay k Q t γ} ≤ k+1 := by
  obtain ⟨γ,hγ,_⟩ := exists_shortestRay hk hd hQ hm t
  obtain ⟨D,hD,hlabel⟩ := ray_labels hk hd hQ hm hq
  exact ⟨⟨γ,hγ⟩,count_by_departure D (fun γ => (hlabel γ).1) hD⟩

end HeunSpectralTrees.Geometry
