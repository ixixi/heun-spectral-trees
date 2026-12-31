module

public import HeunSpectralTrees.Geometry.SimpleDensity
public import HeunSpectralTrees.Geometry.SimpleIntegral
public import HeunSpectralTrees.Geometry.SimpleReciprocal
public import HeunSpectralTrees.Geometry.SimpleJoin
public import HeunSpectralTrees.Geometry.SimpleTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cost of the logarithmic trial path -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {a : ℂ}

theorem logarithmic_error (k : ℕ) (a b : ℂ) (r : ℝ) :
    - ((b/a).re/k)*Real.log r ≤ ((1/‖a‖)/k*|Real.log r|)*‖b‖ := by
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_neg,abs_div,abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  have hh := Complex.abs_re_le_norm (b/a)
  rw [norm_div] at hh
  refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hh (Nat.cast_nonneg k)) (abs_nonneg _)).trans_eq ?_
  ring

theorem IsShortestRay.simple_cost (hγ : IsShortestRay k Q ξ γ)
    (hk : 0 < k) (hm : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^1 * P) (hp : P.eval ξ ≠ 0)
    (ha : a ≠ 0) (he : a^k = P.eval ξ)
    (hx : Tendsto (tipPosition k k ξ γ) (𝓝[>] 0) (𝓝 a)) :
    ∃ B > (0:ℝ), ∀ᶠ b in 𝓝[≠] (0:ℂ), ∀ᶠ s in atTop,
      distanceTo k Q (ξ+b) (ξ+b) {γ s} ≤
        B*‖b‖ - ((b/a).re/k)*Real.log (1/‖b‖) + s := by
  obtain ⟨r,hr,C,hC,h₁⟩ := hγ.simple_reciprocal hk hm hd hQ hM h hp ha he hx
  obtain ⟨B,hB,h₂⟩ := hγ.simple_join hk hm hd hQ hM h hp hx
  obtain ⟨D,hD,h₃⟩ := hγ.exterior_cost hk hd hQ hM hr
  let E := C/(k:ℝ)
  let F := C^2/(2*k)
  let G := (1/‖a‖)/k*|Real.log r|
  have hE : 0 < E := by unfold E; positivity
  have hF : 0 < F := by unfold F; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  refine ⟨B + D + (E*r+F) + G,by positivity,?_⟩
  filter_upwards [norm_to_zero_right.eventually (Ioc_mem_nhdsGT hr),h₂] with b hb hu
  filter_upwards [eventually_ge_atTop r] with s hs
  let c := (b/a).re/k
  have h₄ := intervalIntegral.integral_mono_on hb.2
    ((hγ.continuous_relative hk hd hM hb.1 (ξ+b) r).intervalIntegrable_of_Icc hb.2)
    (simple_integrable hb.1 hb.2 c E F) (fun x hx => by
      have hpos := hb.1.trans_le hx.1
      obtain ⟨hv,hw⟩ := h₁ x ⟨hpos,hx.2⟩
      exact simple_density_bound hk hpos b (hγ.regular hk hd hM hpos).1 hv hw)
  have h₅ := (hγ.trial_tail hk hd hQ hM hb.1 hb.2 (ξ+b)).trans
    (h₄.trans (simple_integral_bound hb.1 hb.2 hE.le hF.le))
  have he' : -c*Real.log r ≤ G*‖b‖ := logarithmic_error k a b r
  have ht := distanceTo_triangle hk hd hM (ξ+b) (ξ+b) (γ ‖b‖) (γ r)
  have ht' := distanceTo_triangle hk hd hM (ξ+b) (ξ+b) (γ r) (γ s)
  change _ ≤ _ - c * _ + _
  linarith [h₃ b s hs,hb.1]

end HeunSpectralTrees.Geometry
