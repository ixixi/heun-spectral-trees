module

public import HeunSpectralTrees.Geometry.Annulus
public import HeunSpectralTrees.Geometry.CollisionCollar
public import HeunSpectralTrees.Geometry.Intermediate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Position estimates in the overlap between the two scales -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


theorem collision_near (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (hb : Tendsto u l (𝓝[≠] 0)) (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hs : Tendsto S l (𝓝[>] 0)) : Tendsto (fun i => G i (S i)) l (𝓝 ξ) := by
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin hb).const_add ξ
  rw [add_zero] at ht
  rw [Metric.tendsto_nhds]
  intro R hR
  obtain ⟨_,_,L,hL,h⟩ := collision_collar hk hd hQ hM ξ hR
  filter_upwards [ht.eventually h,hg,hs.eventually (Ioc_mem_nhdsGT hL)] with i he hi hs'
  rw [dist_eq_norm]
  exact (he _ hi).1 _ ⟨hs'.1.le,hs'.2⟩

theorem collision_far (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0)) (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hs : Tendsto S l (𝓝[>] 0))
    (hS : Tendsto (fun i => S i/collisionScale k m P ξ (u i)) l atTop) :
    Tendsto (fun i => ‖(G i (S i)-ξ)/u i‖) l atTop := by
  obtain ⟨C,hC,hdia⟩ := collision_diameter hk hd hM hm h hp
  rw [Filter.tendsto_atTop]
  intro K
  let R := max 1 K
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hu := (tendsto_nhds_of_tendsto_nhdsWithin hb).norm.const_mul R
  rw [norm_zero,mul_zero] at hu
  have hU : Tendsto (fun i => R*‖u i‖) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu,(hb.eventually self_mem_nhdsWithin).mono
      fun _ hi => mul_pos hR (norm_pos_iff.mpr hi)⟩
  let A := ‖P.eval ξ‖ ^ (1/(k:ℝ))
  have ha : 0 < A := Real.rpow_pos_of_pos (norm_pos_iff.mpr hp) _
  filter_upwards [hU.eventually hdia,hg,hs.eventually self_mem_nhdsWithin,
    hb.eventually self_mem_nhdsWithin,
    hS.eventually (eventually_gt_atTop (C*R^collisionExponent k m*A))]
    with i h₁ hi hs₀ hu₀ h₂
  apply (le_max_right (1:ℝ) K).trans
  rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr hu₀)]
  by_contra! h₃
  have h₄ : ‖ξ+u i-ξ‖ ≤ R*‖u i‖ := by
    rw [add_sub_cancel_left]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  have h₅ := h₁ _ h₄ _ _ h₄ h₃.le
  rw [hi.time (show 0 < S i from hs₀).le,Real.mul_rpow hR.le (norm_nonneg _)] at h₅
  have h₆ := (lt_div_iff₀ (collisionScale_pos k m hp hu₀)).mp h₂
  rw [collisionScale,mul_assoc (C*R^collisionExponent k m),
    mul_div_cancel₀ _ ha.ne'] at h₆
  exact h₆.not_ge (by rwa [mul_assoc])

theorem collision_inverse (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0)) (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hs : Tendsto S l (𝓝[>] 0))
    (hS : Tendsto (fun i => S i/collisionScale k m P ξ (u i)) l atTop) :
    Tendsto (fun i => u i / (G i (S i)-(ξ+u i))) l (𝓝 0) := by
  have h₀ := collision_far hk hm hd hM h hp hb hg hs hS
  have h₁ : Tendsto (fun i => ‖(G i (S i)-(ξ+u i))/u i‖) l atTop := by
    rw [Filter.tendsto_atTop]
    intro K
    filter_upwards [h₀.eventually (eventually_ge_atTop (K+1)),
      hb.eventually self_mem_nhdsWithin] with i hi hn
    rw [← sub_sub,sub_div,div_self (show u i ≠ 0 from hn)]
    linarith [norm_le_norm_sub_add ((G i (S i)-ξ)/u i) 1,norm_one (α := ℂ)]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply h₁.inv_tendsto_atTop.congr'
  exact Eventually.of_forall fun i => by simp

end HeunSpectralTrees.Geometry
