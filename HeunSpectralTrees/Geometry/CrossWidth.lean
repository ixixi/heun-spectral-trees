module

public import HeunSpectralTrees.Geometry.CrossLift
public import HeunSpectralTrees.Geometry.Projection
import Mathlib.Tactic.Linarith

/-! # Endpoint control of the secant between distinct rays -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology Real ComplexConjugate

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ δ : ℝ → ℂ} {B : ℝ × ℝ → ℝ}

theorem CrossLift.atZero_width (hb : CrossLift γ δ B)
    (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : u ≠ v)
    (h₁ : Tendsto (fun s => unitDirection (γ s-t)) (𝓝[>] 0) (𝓝 u))
    (h₂ : Tendsto (fun s => unitDirection (δ s-t)) (𝓝[>] 0) (𝓝 v)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), |B (s,0) - B (0,s)| < π := by
  let a := conj (u-v)
  obtain ⟨hp,hn⟩ := unit_separation hu hv he
  have hm : 0 < (-a*v).re := by rw [neg_mul,Complex.neg_re]; exact neg_pos.mpr hn
  obtain ⟨R,hR,hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((positive_projection_limit h₁ hp).and (positive_projection_limit h₂ hm))
  filter_upwards [Ioo_mem_nhdsGT hR] with s hs
  have hp₁ : ∀ r ∈ Ioo 0 R, (a*t).re < (a*γ r).re ∧ (a*δ r).re < (a*t).re := by
    intro r h
    have h₃ : 0 < (a*(γ r-t)).re := (hr h).1
    have h₄ : 0 < (-a*(δ r-t)).re := (hr h).2
    rw [mul_sub,Complex.sub_re] at h₃
    rw [neg_mul,mul_sub,Complex.neg_re,Complex.sub_re] at h₄
    exact ⟨sub_pos.mp h₃,by linarith⟩
  refine hb.width hs.1 (a := a) ?_ ?_ hγ.2.1 hδ.2.1
  · intro r h
    rw [mul_sub,Complex.sub_re,sub_pos]
    rcases h.1.eq_or_lt with hr'|hr'
    · rw [← hr',hδ.1 0 le_rfl]
      exact (hp₁ _ hs).1
    · exact (hp₁ _ ⟨hr',h.2.trans_lt hs.2⟩).2.trans (hp₁ _ hs).1
  · intro r h
    rw [mul_sub,Complex.sub_re,sub_pos]
    rcases h.1.eq_or_lt with hr'|hr'
    · rw [← hr',hγ.1 0 le_rfl]
      exact (hp₁ _ hs).2
    · exact (hp₁ _ hs).2.trans (hp₁ _ ⟨hr',h.2.trans_lt hs.2⟩).1

theorem CrossLift.atTop_width (hb : CrossLift γ δ B)
    (hγ : IsShortestRay k Q t γ) (hδ : IsShortestRay k Q t δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hne : γ ≠ δ) :
    ∀ᶠ s in atTop, |B (s,0) - B (0,s)| < π := by
  let a := conj (terminalDirection γ - terminalDirection δ)
  obtain ⟨hp,hn⟩ := unit_separation (hγ.terminal_directions hk hd hQ hm).1
    (hδ.terminal_directions hk hd hQ hm).1
    (fun he => hne (hγ.eq_of_terminal hδ hk hd hQ hm he))
  have h₀ : 0 < (-a * terminalDirection δ).re := by
    rw [neg_mul,Complex.neg_re]
    exact neg_pos.mpr hn
  have hu := hγ.projection_limit hk hd hQ hm hp
  have hv := hδ.projection_limit hk hd hQ hm h₀
  obtain ⟨x,hx⟩ := lower_bound_of_atTop
    (Complex.continuous_re.comp (continuous_const.mul hγ.2.1)) hu
  obtain ⟨y,hy⟩ := lower_bound_of_atTop
    (Complex.continuous_re.comp (continuous_const.mul hδ.2.1)) hv
  filter_upwards [eventually_gt_atTop 0,hu.eventually (eventually_gt_atTop (-y)),
    hv.eventually (eventually_gt_atTop (-x))] with s hs h₁ h₂
  change -y < (a*γ s).re at h₁
  change -x < (-a*δ s).re at h₂
  rw [neg_mul,Complex.neg_re] at h₂
  refine hb.width hs (a := a) ?_ ?_ hγ.2.1 hδ.2.1
  · intro r h
    have z : y ≤ (-a*δ r).re := hy r h.1
    rw [neg_mul,Complex.neg_re] at z
    rw [mul_sub,Complex.sub_re]
    linarith
  · intro r h
    have z : x ≤ (a*γ r).re := hx r h.1
    rw [mul_sub,Complex.sub_re]
    linarith

end HeunSpectralTrees.Geometry
