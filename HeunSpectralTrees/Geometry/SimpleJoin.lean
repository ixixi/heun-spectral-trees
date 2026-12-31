module

public import HeunSpectralTrees.Geometry.SimpleTip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joining at time equal to the parameter distance -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {a : ℂ}

theorem norm_to_zero_right : Tendsto (fun b : ℂ => ‖b‖) (𝓝[≠] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [norm_zero] using!
      (continuous_norm.tendsto (0:ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with _ hb using norm_pos_iff.mpr hb

theorem IsShortestRay.simple_join (hγ : IsShortestRay k Q ξ γ)
    (hk : 0 < k) (hm : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^1 * P) (hp : P.eval ξ ≠ 0)
    (hx : Tendsto (tipPosition k k ξ γ) (𝓝[>] 0) (𝓝 a)) :
    ∃ C > (0:ℝ), ∀ᶠ b in 𝓝[≠] (0:ℂ),
      distanceTo k Q (ξ+b) (ξ+b) {γ ‖b‖} ≤ C*‖b‖ := by
  let A := ‖a‖+1
  have hA : 1 ≤ A := le_add_of_nonneg_left (norm_nonneg _)
  have hA' := zero_lt_one.trans_le hA
  have h₁ : Tendsto (fun b : ℂ => A*‖b‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using! (tendsto_nhds_of_tendsto_nhdsWithin norm_to_zero_right).const_mul A
    · filter_upwards [self_mem_nhdsWithin] with _ hb using mul_pos hA' (norm_pos_iff.mpr hb)
  obtain ⟨C,hC,h₂⟩ := collision_diameter hk hd hM hm h hp
  have h₃ := (hγ.simple_velocity hk hd hQ hM h hp hx).1.comp norm_to_zero_right
  refine ⟨C*A,mul_pos hC hA',?_⟩
  filter_upwards [h₁.eventually h₂,h₃.norm.eventually (gt_mem_nhds (lt_add_one ‖a‖)),
    self_mem_nhdsWithin] with b hb hc hn
  have hd' : ‖ξ+b-ξ‖ ≤ A*‖b‖ := by
    rw [add_sub_cancel_left]
    exact le_mul_of_one_le_left (norm_nonneg _) hA
  change ‖(γ ‖b‖-ξ)/(‖b‖:ℂ)‖ < A at hc
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_lt_iff₀ (norm_pos_iff.mpr hn)] at hc
  have he := hb _ hd' _ _ hd' hc.le
  rw [show collisionExponent k 1 = 1 by simp [collisionExponent],Real.rpow_one,← mul_assoc] at he
  exact he

end HeunSpectralTrees.Geometry
