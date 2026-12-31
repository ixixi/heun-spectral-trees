module

public import HeunSpectralTrees.Geometry.Annulus
public import HeunSpectralTrees.Geometry.Outward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Every annular passage before the first outer exit is strictly outward -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {Q P : Polynomial ℂ} {γ : ℝ → ℂ} {t ξ : ℂ} {s L : ℝ}

theorem radius_sq_deriv (hg : DifferentiableAt ℝ γ s) (hn : deriv γ s ≠ 0) (ξ : ℂ) :
    HasDerivAt (fun s => ‖γ s - ξ‖ ^ 2)
      (2 * (departureRatio ξ γ s).re * Complex.normSq (deriv γ s)) s := by
  have h := (hg.hasDerivAt.sub_const ξ).norm_sq
  convert! h using 1
  rw [departureRatio,Complex.div_re,Complex.inner]
  have hp := (Complex.normSq_pos.mpr hn).ne'
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  field_simp
  ring

theorem annular_escape (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hm' : m < k) (hp : P.eval ξ ≠ 0) :
    ∃ R > (0:ℝ), ∀ (t : ℂ) (γ : ℝ → ℂ), IsShortestRay k Q t γ →
      ∀ L : ℝ, (∀ s ∈ Icc 0 L, ‖γ s-ξ‖ ≤ R) →
      (∀ s ∈ Icc 0 L, 3 * ‖t-ξ‖ < ‖γ s-ξ‖ →
        0 < deriv (fun x => ‖γ x - ξ‖ ^ 2) s) ∧
      ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, x < y → 3 * ‖t-ξ‖ < ‖γ x-ξ‖ →
        ‖γ x-ξ‖ < ‖γ y-ξ‖ := by
  obtain ⟨R,hR,hp'⟩ := annular_threshold hp
  refine ⟨R,hR,?_⟩
  intro t γ hγ L hL
  let f := fun s => ‖γ s - ξ‖ ^ 2
  let g := fun s => (departureRatio ξ γ s).re
  let r := (3 * ‖t-ξ‖)^2
  have hf : Continuous f := (hγ.2.1.sub continuous_const).norm.pow _
  have h₀ : f 0 ≤ r := by
    unfold f r
    rw [hγ.1 0 le_rfl]
    nlinarith [sq_nonneg ‖t-ξ‖]
  have hh (s : ℝ) (hs : s ∈ Ioc 0 L) (hr : r < f s) :
      DifferentiableAt ℝ f s ∧ (g s ≤ 0 → deriv f s ≤ 0) ∧ 0 < deriv g s := by
    have hlt : 3 * ‖t-ξ‖ < ‖γ s-ξ‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hr
    have hn : γ s ≠ ξ := sub_ne_zero.mp (norm_pos_iff.mp (lt_of_le_of_lt (by positivity) hlt))
    have hv := hγ.velocity_ne_zero hk hd hQ hm hs.1
    have h₁ := radius_sq_deriv (hγ.differentiableAt hk hd hm hs.1) hv ξ
    refine ⟨h₁.differentiableAt,?_,?_⟩
    · intro he
      change deriv (fun x => ‖γ x-ξ‖^2) s ≤ 0
      rw [h₁.deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two he)
        (Complex.normSq_nonneg _)
    · have h₂ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
        (hγ.center_ratio_deriv hk hd hQ hm h hs.1 hn)
      change 0 < deriv (Complex.reCLM ∘ departureRatio ξ γ) s
      rw [h₂.deriv]
      exact annular_increment_pos hm' hn hlt.le (hp' _ (hL _ (Ioc_subset_Icc_self hs)))
  have hpos (s : ℝ) (hs : s ∈ Icc 0 L) (hr : r < f s) : 0 < deriv f s := by
    have hs' := lt_of_le_of_ne hs.1 (fun he => hr.not_ge (he ▸ h₀))
    have hv := hγ.velocity_ne_zero hk hd hQ hm hs'
    have he := above_threshold_positive hf h₀ hh hs hr
    unfold f
    rw [(radius_sq_deriv (hγ.differentiableAt hk hd hm hs') hv ξ).deriv]
    exact mul_pos (mul_pos zero_lt_two he) (Complex.normSq_pos.mpr hv)
  constructor
  · exact fun s hs hr => hpos _ hs (pow_lt_pow_left₀ hr (by positivity) (by decide))
  intro x hx y hy hxy hr
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  exact above_threshold_increasing hf (fun u hu => hpos u (Ioc_subset_Icc_self hu))
    hx hy hxy (pow_lt_pow_left₀ hr (by positivity) (by decide))

end HeunSpectralTrees.Geometry
