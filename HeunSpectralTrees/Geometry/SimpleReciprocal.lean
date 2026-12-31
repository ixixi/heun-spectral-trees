module

public import HeunSpectralTrees.Geometry.SimpleDeviation
public import HeunSpectralTrees.Geometry.TrialDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bounded error after removing the reciprocal singularity -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {a : ℂ}

theorem IsShortestRay.simple_reciprocal (hγ : IsShortestRay k Q ξ γ)
    (hk : 0 < k) (hm : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^1 * P) (hp : P.eval ξ ≠ 0)
    (ha : a ≠ 0) (he : a^k = P.eval ξ)
    (hx : Tendsto (tipPosition k k ξ γ) (𝓝[>] 0) (𝓝 a)) :
    ∃ r > (0:ℝ), ∃ C > (0:ℝ), ∀ s ∈ Ioc 0 r,
      ‖(γ s-ξ)⁻¹ - (a*(s:ℂ))⁻¹‖ ≤ C ∧ s/‖γ s-ξ‖ ≤ C := by
  obtain ⟨c,hc⟩ := hγ.simple_velocity_slope hk hd hQ hM h hp ha he hx
  obtain ⟨D,hD,hd'⟩ := simple_deviation (hγ.1 0 le_rfl) hγ.2.1
    (fun _ hs => hγ.differentiableAt hk hd hM hs)
    (hγ.simple_velocity hk hd hQ hM h hp hx).1 hc
  obtain ⟨r,hr,hl⟩ := Metric.mem_nhdsWithin_iff.mp hd'
  obtain ⟨B,hB,hb⟩ := hγ.trial_growth hk hm hd hQ hM h hp
  have hα : collisionExponent k 1 = 1 := by simp [collisionExponent]
  simp only [hα,inv_one,Real.rpow_one] at hb
  have ha' := norm_pos_iff.mpr ha
  refine ⟨r/2,half_pos hr,max B (D*B/‖a‖),hB.trans_le (le_max_left _ _),?_⟩
  intro s hs
  have hp' : 0 < s := hs.1
  have hz := sub_ne_zero.mpr (hγ.regular hk hd hM hp').1
  have hs' := Complex.ofReal_ne_zero.mpr hp'.ne'
  have hn := hl (show s ∈ ball (0:ℝ) r ∩ Ioi 0 from
    ⟨by rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hp']
        exact hs.2.trans_lt (half_lt_self hr),hs.1⟩)
  refine ⟨?_,(hb _ hp').trans (le_max_left _ _)⟩
  apply le_trans _ (le_max_right _ _)
  rw [norm_sub_rev,inv_sub_inv (mul_ne_zero ha hs') hz,norm_div,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp']
  have hz' := norm_pos_iff.mpr hz
  apply (div_le_div_of_nonneg_right hn (by positivity : 0 ≤ ‖a‖*s*‖γ s-ξ‖)).trans
  have hb' := (div_le_iff₀ hz').mp (hb _ hp')
  field_simp
  rwa [mul_comm] at hb'

end HeunSpectralTrees.Geometry
