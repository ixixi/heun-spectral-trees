module

public import HeunSpectralTrees.Geometry.InnerEnd
public import HeunSpectralTrees.Geometry.InnerGeodesic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Size of the radial ratio at bounded inner time -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


theorem IsShortestRay.ratio_norm {t : ℂ} (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k) (ξ : ℂ) {s : ℝ} (hs : 0 < s) :
    ‖departureRatio ξ γ s‖ = density k Q t (γ s) * ‖γ s-ξ‖ := by
  have he : (deriv γ s)⁻¹ ^ k = (γ s-t) / Q.eval (γ s) := by
    have ht := sub_ne_zero.mpr (hγ.regular hk hd hM hs).1
    rw [inv_pow,← hγ.arclength hk hd hQ hM hs,div_mul_eq_div_div,div_self ht,one_div]
  rw [departureRatio,div_eq_mul_inv,norm_mul,density_of_kth_power hk he,mul_comm]

theorem collision_ratio_bound [l.NeBot] (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hm' : 0 < m) (hγ : Tendsto (fun i => innerRay k m P ξ (u i) (G i)) l (𝓝 γ))
    (M : ℝ) (hM' : 0 < M) :
    ∃ C : ℝ, ∀ᶠ i in l, ‖departureRatio ξ (G i) (collisionScale k m P ξ (u i)*M)‖ ≤
      C * collisionScale k m P ξ (u i) := by
  let w := fun i => innerRay k m P ξ (u i) (G i) M
  have hw : Tendsto w l (𝓝 (γ M)) := tendsto_pi_nhds.mp hγ M
  have hne := inner_nonzero hk hm hm'
    (innerRay_limit hk hm hQ.ne_zero hM h hp hb hg hγ) hM'
  have hρ : Tendsto (fun i => density k (X^m) 1 (w i)) l (𝓝 (density k (X^m) 1 (γ M))) := by
    simp only [inner_density]
    exact ((hw.sub_const 1).norm.rpow_const (Or.inr (by positivity))).mul
      (hw.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hne)))
  have hc : ContinuousAt (collisionFactor k P ξ) ξ := continuousAt_const.div
    ((P.continuous.norm.rpow_const (fun _ => Or.inr (by positivity :
      0 ≤ 1/(k:ℝ)))).continuousAt) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) _).ne'
  have hz := ((tendsto_nhds_of_tendsto_nhdsWithin hb).mul hw).const_add ξ
  rw [zero_mul,add_zero] at hz
  have ht := ((hc.tendsto.comp hz).mul hρ).mul hw.norm
  refine ⟨collisionFactor k P ξ ξ * density k (X^m) 1 (γ M) * ‖γ M‖ + 1,?_⟩
  filter_upwards [hg,hb.eventually self_mem_nhdsWithin,ht.eventually (ge_mem_nhds (lt_add_one _))]
    with i hi hn hu
  let s := collisionScale k m P ξ (u i)*M
  have hs := collisionScale_pos k m hp hn
  have he : ξ + u i * w i = G i s := by
    unfold w innerRay
    rw [mul_div_cancel₀ _ (show u i ≠ 0 from hn),add_sub_cancel]
  rw [hi.ratio_norm hk hd hQ hM ξ (mul_pos hs hM'),← he,add_sub_cancel_left,norm_mul,
    ← mul_assoc,collision_density k h hp hn, mul_assoc,mul_assoc,mul_comm _ (collisionScale _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact hu) hs.le

end HeunSpectralTrees.Geometry
