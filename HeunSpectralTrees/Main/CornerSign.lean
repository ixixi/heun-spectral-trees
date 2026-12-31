module

public import HeunSpectralTrees.Geometry.Orientation
public import HeunSpectralTrees.Periods.NormalCoordinate
import Mathlib.Tactic.Linarith

/-! # Side tests in a transverse action coordinate -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set
open scoped Topology

variable {A B C : ℂ → ℂ} {t : ℂ}

theorem transverse_ratio (ha : AnalyticAt ℂ A t) (hb : AnalyticAt ℂ B t)
    (hc : AnalyticAt ℂ C t) (hn : deriv A t ≠ deriv B t) :
    Tendsto (fun z ↦ actionChart A C t z / actionChart A B t z) (𝓝[≠] t)
      (𝓝 ((deriv C t - deriv A t) / (deriv B t - deriv A t))) := by
  have h₁ := hasDerivAt_iff_tendsto_slope.mp
    (ha.differentiableAt.hasDerivAt.fun_sub hc.differentiableAt.hasDerivAt)
  have h₂ := hasDerivAt_iff_tendsto_slope.mp
    (ha.differentiableAt.hasDerivAt.fun_sub hb.differentiableAt.hasDerivAt)
  rw [← neg_div_neg_eq, neg_sub, neg_sub]
  apply (h₁.div h₂ (sub_ne_zero.mpr hn)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Pi.div_apply,slope_def_field,slope_def_field,div_div_div_cancel_right₀ (sub_ne_zero.mpr hz)]
  rfl

theorem compare_third (ha : AnalyticAt ℂ A t) (hb : AnalyticAt ℂ B t)
    (hc : AnalyticAt ℂ C t) (hn : deriv A t ≠ deriv B t)
    (he : (A t).re = (C t).re) (hs : signedArea (deriv A t) (deriv B t) (deriv C t) ≠ 0) :
    ∀ᶠ z in 𝓝 t, (actionChart A B t z).re = 0 → 0 < (actionChart A B t z).im →
      (C z).re ≠ (A z).re ∧
      ((C z).re < (A z).re ↔ signedArea (deriv A t) (deriv B t) (deriv C t) < 0) := by
  let R := fun z ↦ (actionChart A C t z / actionChart A B t z).im
  have hR : Tendsto R (𝓝[≠] t)
      (𝓝 (signedArea (deriv A t) (deriv B t) (deriv C t) /
        normSq (deriv B t - deriv A t))) := by
    rw [← ratio_im]
    exact continuous_im.continuousAt.tendsto.comp (transverse_ratio ha hb hc hn)
  have hpos := normSq_pos.mpr (sub_ne_zero.mpr hn.symm)
  have hsg : ∀ᶠ z in 𝓝[≠] t, R z ≠ 0 ∧
      (R z < 0 ↔ signedArea (deriv A t) (deriv B t) (deriv C t) < 0) := by
    rcases lt_or_gt_of_ne hs with h|h
    · filter_upwards [hR.eventually (gt_mem_nhds (div_neg_of_neg_of_pos h hpos))] with z hz
      exact ⟨ne_of_lt hz,iff_of_true hz h⟩
    · filter_upwards [hR.eventually (lt_mem_nhds (div_pos h hpos))] with z hz
      exact ⟨ne_of_gt hz,iff_of_false (not_lt_of_ge (le_of_lt hz)) h.not_gt⟩
  rw [eventually_nhdsWithin_iff] at hsg
  filter_upwards [hsg] with z hz h₀ h₁
  have hzt : z ≠ t := by
    rintro rfl
    simp [actionChart] at h₁
  obtain ⟨hr,hiff⟩ := hz hzt
  have h₂ : 0 < normSq (actionChart A B t z) := normSq_pos.mpr fun h ↦ by
    simp [h] at h₁
  have h₃ : (actionChart A C t z).re = (A z).re - (C z).re := by simp [actionChart,he]
  dsimp only [R] at hr hiff
  simp only [div_im,h₀,h₃,mul_zero,zero_div,zero_sub] at hr hiff
  refine ⟨fun h ↦ hr (by simp [h]),?_⟩
  rw [← hiff]
  rw [neg_neg_iff_pos,lt_div_iff₀ h₂,zero_mul,mul_pos_iff_of_pos_right h₁,sub_pos]

end HeunSpectralTrees.Planar
