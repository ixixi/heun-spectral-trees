module

public import HeunSpectralTrees.Geometry.MovingHeight
public import HeunSpectralTrees.Geometry.DepartureSlope
public import HeunSpectralTrees.Geometry.Scaled
import Mathlib.Tactic.Linarith

/-! # Uniform localization at departure away from the fixed roots -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {a : ℂ}

theorem uniform_start (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial ξ).rootMultiplicity z < k) (a : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ τ > (0:ℝ), ∀ᶠ p in 𝓝 (ξ,a), ∀ γ, IsShortestRay k (rootPolynomial p.1) p.2 γ →
      ∀ s ∈ Icc 0 τ, dist (γ s) a < ρ := by
  obtain ⟨δ,hδ,hexit⟩ := positive_exit_cost k (monic_rootPolynomial ξ).ne_zero a a hρ
  have he : 0 < δ/3 := by linarith
  refine ⟨δ/3,he,?_⟩
  filter_upwards [moving_tip_cost hk hm (continuous_fst.tendsto (ξ,a))
    (continuous_snd.tendsto (ξ,a)) he] with p hp γ hγ s hs
  have htime := hγ.2.2.1 0 s le_rfl hs.1
  rw [hγ.1 0 le_rfl,sub_zero] at htime
  have h₁ : |distanceTo k (rootPolynomial p.1) p.2 p.2 {γ s} -
      distanceTo k (rootPolynomial ξ) a a {γ s}| ≤ δ/3 := hp _
  rw [dist_eq_norm]
  by_contra! h
  have h₂ := le_csInf (pathCosts_nonempty hk (natDegree_rootPolynomial ξ) hm a a (γ s))
    (hexit (γ s) h)
  change δ ≤ distanceTo k (rootPolynomial ξ) a a {γ s} at h₂
  linarith [hs.2,(abs_le.mp h₁).1]

theorem uniform_scaled_power (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial ξ).rootMultiplicity z < k)
    (hq : (rootPolynomial ξ).eval a ≠ 0)
    {V : Set ℂ} (hV : V ∈ 𝓝 ((coneExponent k:ℂ)^k * (rootPolynomial ξ).eval a)) :
    ∃ τ > (0:ℝ), ∀ᶠ p in 𝓝 (ξ,a), ∀ γ, IsShortestRay k (rootPolynomial p.1) p.2 γ →
      ∀ s ∈ Ioc 0 τ, scaledPosition k p.2 γ s ^ (k+1) ∈ V := by
  let c := (coneExponent k:ℂ)
  let F := fun q : ℂ × (Fin (k+1) → ℂ) × ℂ => q.1 ^ k *
    (rootPolynomial q.2.1).eval q.2.2
  have hc : Continuous F := (continuous_fst.pow _).mul
    ((continuous_eval_labels k).comp continuous_snd)
  obtain ⟨δ,hδ,hf⟩ := Metric.eventually_nhds_iff.mp
    ((hc.tendsto (c,ξ,a)).eventually (show ∀ᶠ y in 𝓝 (F (c,ξ,a)), y ∈ V from hV))
  have hder := (departureSlope_continuousAt hq).tendsto
  rw [departureSlope_self] at hder
  obtain ⟨r,hr,hsmall⟩ := Metric.eventually_nhds_iff.mp
    (hder.eventually (ball_mem_nhds _ (half_pos hδ)))
  obtain ⟨τ,hτ,hstart⟩ := uniform_start hk hm a (lt_min hr hδ)
  refine ⟨τ,hτ,?_⟩
  filter_upwards [hstart,ball_mem_nhds (ξ,a) (lt_min hr hδ),
    (continuous_fst.tendsto (ξ,a)).eventually (eventually_multiplicity_lt hm),
    ((continuous_eval_labels k).continuousAt (x := (ξ,a))).eventually_ne hq] with p hp hnear hm' hq' γ hγ s hs
  rw [mem_ball] at hnear
  have hd := natDegree_rootPolynomial p.1
  have hP := monic_rootPolynomial p.1
  have h₁ : ‖departureRatio p.2 γ s / (s:ℂ) - c‖ ≤ δ/2 := by
    apply hγ.ratio_bound hk hd hP hm' hq' hs.1
    intro u hu
    have hu' := hp γ hγ u ⟨hu.1,hu.2.le.trans hs.2⟩
    have hv := hsmall (show dist (p,γ u) ((ξ,a),a) < r by
      rw [Prod.dist_eq]
      exact max_lt (lt_min_iff.mp hnear).1 (lt_min_iff.mp hu').1)
    rw [dist_eq_norm] at hv
    exact hv.le
  have h₂ : dist p.1 ξ < δ := by
    rw [Prod.dist_eq] at hnear
    exact (max_lt_iff.mp (lt_min_iff.mp hnear).2).1
  have h₃ := hf (show dist (departureRatio p.2 γ s / (s:ℂ),p.1,γ s) (c,ξ,a) < δ by
    rw [Prod.dist_eq,Prod.dist_eq,dist_eq_norm]
    exact max_lt (h₁.trans_lt (half_lt_self hδ))
      (max_lt h₂ (lt_min_iff.mp (hp γ hγ s ⟨hs.1.le,hs.2⟩)).2))
  unfold F at h₃
  dsimp only at h₃
  rw [div_pow,hγ.ratio_pow hk hd hP hm' hs.1,div_right_comm,
    div_mul_cancel₀ _ (hγ.regular hk hd hm' hs.1).2] at h₃
  rw [scaledPosition,div_pow,departureScale_pow k hs.1]
  exact h₃

end HeunSpectralTrees.Geometry
