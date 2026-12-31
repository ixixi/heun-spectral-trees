module

public import HeunSpectralTrees.Geometry.InnerExpansion
public import HeunSpectralTrees.Geometry.InnerPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Analytic remainders on the connected exterior slit -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {F : ℂ → ℂ}

theorem far_constant {G : ℂ → ℂ}
    (h : ∀ᶠ u in 𝓝 (0:ℂ), ∀ z ∈ innerSlit, z⁻¹ = u → HasDerivAt G 0 z) :
    ∃ R > (1:ℝ), ∃ c : ℂ, ∀ z ∈ exteriorSlit R, G z = c := by
  obtain ⟨r,hr,h₁⟩ := Metric.eventually_nhds_iff_ball.mp h
  let R := max 2 r⁻¹
  have hR : 1 < R := (show (1:ℝ) < 2 by norm_num).trans_le (le_max_left _ _)
  have hR' := zero_lt_one.trans hR
  have h₂ (z) (hz : z ∈ exteriorSlit R) : HasDerivAt G 0 z := by
    apply h₁ z⁻¹ _ _ (exteriorSlit_subset hR.le hz) rfl
    rw [mem_ball,dist_zero_right,norm_inv,inv_lt_comm₀ (hR'.trans hz.1) hr]
    exact (le_max_right _ _).trans_lt hz.1
  have h₃ : (↑(R+1):ℂ) ∈ exteriorSlit R := by
    have hp := add_pos hR' zero_lt_one
    exact ⟨by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]; linarith,Or.inl hp⟩
  refine ⟨R,hR,G (↑(R+1):ℂ),fun z hz => ?_⟩
  exact (exteriorSlit_open R).is_const_of_deriv_eq_zero (exteriorSlit_connected hR')
    (show DifferentiableOn ℂ G (exteriorSlit R) from fun x hx =>
      (h₂ x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h₂ x hx).deriv) hz h₃

theorem inner_power_expansion (hk : 0 < k) (hm : m < k)
    (ha : collisionExponent k m < 1)
    (hF : ∀ z ∈ innerSlit, HasDerivAt F (innerForm k m z) z) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ ∃ R > (1:ℝ), ∃ c : ℂ,
      ∀ z ∈ exteriorSlit R, F z = innerPowerMain (collisionExponent k m) B z + c := by
  obtain ⟨B,hB,he⟩ := inner_power_correction k ha
  have h₁ : ∀ᶠ u in 𝓝 (0:ℂ), ∀ z ∈ innerSlit, z⁻¹ = u →
      HasDerivAt (fun z => F z - innerPowerMain (collisionExponent k m) B z) 0 z := by
    filter_upwards [he,hB.eventually_analyticAt] with u hu hbu z hz huz
    subst u
    have hd : HasDerivAt (innerPowerMain (collisionExponent k m) B) (innerForm k m z) z :=
      innerPowerMain_deriv (collisionExponent_pos hk hm) (innerSlit_sub hz) hbu hu
    simpa only [sub_self] using! (hF z hz).fun_sub hd
  obtain ⟨R,hR,c,hc⟩ := far_constant h₁
  exact ⟨B,hB,R,hR,c,fun z hz => (sub_eq_iff_eq_add'.mp (hc z hz))⟩

theorem inner_log_expansion (ha : collisionExponent k m = 1)
    (hF : ∀ z ∈ innerSlit, HasDerivAt F (innerForm k m z) z) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧ B 0 = 0 ∧ ∃ R > (1:ℝ), ∃ c : ℂ,
      ∀ z ∈ exteriorSlit R, F z = innerLogMain k B z + c := by
  obtain ⟨B,hB,h₀,he⟩ := inner_log_correction k
  have h₁ : ∀ᶠ u in 𝓝 (0:ℂ), ∀ z ∈ innerSlit, z⁻¹ = u →
      HasDerivAt (fun z => F z - innerLogMain k B z) 0 z := by
    filter_upwards [he,hB.eventually_analyticAt] with u hu hbu z hz huz
    subst u
    have hd : HasDerivAt (innerLogMain k B) (innerForm k m z) z := by
      rw [innerForm,ha,Complex.ofReal_one,sub_self,Complex.cpow_zero,mul_one]
      exact innerLogMain_deriv (innerSlit_sub hz) hbu hu
    simpa only [sub_self] using! (hF z hz).fun_sub hd
  obtain ⟨R,hR,c,hc⟩ := far_constant h₁
  exact ⟨B,hB,h₀,R,hR,c,fun z hz => sub_eq_iff_eq_add'.mp (hc z hz)⟩

end HeunSpectralTrees.Geometry
