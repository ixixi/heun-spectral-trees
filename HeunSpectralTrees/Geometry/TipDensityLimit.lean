module

public import HeunSpectralTrees.Geometry.TipDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Density limit on a single incident edge at a simple root -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B a : ℝ} {V R : AnnularPair → ℂ} {A D C : ℂ → ℂ}
    {b L v : ℂ}


open scoped Real
variable {φ : ℝ} {B' : ℂ → ℂ}


open Planar Selection
open scoped Real

theorem RootInput.simple_density (H : RootInput k 1 Q P ξ)
    (h₀ : ¬ IsTie k Q ξ) (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    {F : ι → ℝ → ℂ} (hf : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (F i))
    (hne : ∀ᶠ i in l, G i ≠ F i) :
    Tendsto (fun i => ‖(rayMoment (G i) (ξ+u i) - rayMoment (F i) (ξ+u i))/(k:ℂ)‖/(2*π))
      l (𝓝 ((‖P.eval ξ‖ ^ (1/(k:ℝ)))⁻¹ / k)) := by
  obtain ⟨δ,hδ,_⟩ := exists_shortestRay H.hk H.hd H.hQ H.hM ξ
  let θ := (initialDirection ξ δ).arg
  have h₁ := (initial_labels H.hk H.hd H.hQ H.hM ξ).2 ⟨δ,hδ⟩
  have ht : initialDirection ξ δ = phase θ := by
    unfold θ
    rw [phase_arg (norm_ne_zero_iff.mp (h₁.trans_ne one_ne_zero)),
      unitDirection,h₁,Complex.ofReal_one,div_one]
  have hv : phase (θ-π) = -initialDirection ξ δ := by
    rw [phase_sub,phase_pi,div_neg,div_one,ht]
  have hu : Tendsto u l (towardAngle (θ-π)) := by
    rw [towardAngle_iff,hv]
    refine ⟨hb,one_ray_tie_limit H.hk H.hm H.hd H.hQ H.hM H.h H.hp H.hm' hδ h₀ hb ?_⟩
    filter_upwards [hg,hf,hne] with i hi hj hn
    exact ⟨_,_,hi,hj,hn⟩
  obtain ⟨V,R,ρ,r,D,C,hx⟩ := root_expansion H.hk H.hm H.hm' H.hp
  obtain ⟨A,s,B,hA⟩ := hδ.outer_stem H.hk H.hm H.hd H.hQ H.hM H.h H.hp ht
    hx.outer_pos hx.inner_gt hx.domain
  let f := rootBranch k 1 P ξ θ π A D C
  let g := rootBranch k 1 P ξ θ (-π) A D C
  have hw : ∀ᶠ b in towardAngle (θ-π), ∀ η, IsShortestRay k Q (ξ+b) η →
      Complex.exp (f b) = terminalCoefficient η ∨ Complex.exp (g b) = terminalCoefficient η := by
    apply H.toward_winner
    intro L G hb' hv' hG η γ a hn hl
    have e : η = δ := by_contra fun hne => h₀ ⟨η,δ,hn.1,hδ,hne⟩
    subst η
    have ha : phase a = phase π := by
      apply mul_left_cancel₀ (phase_ne (θ-π))
      rw [← hn.2.2.1,phase_sub,div_mul_cancel₀ _ (phase_ne _),ht]
    have hea : a = π ∨ a = -π := by
      by_cases he : a = π
      · exact Or.inl he
      have h := phase_endpoint hn.2.1 ⟨by linarith [Real.pi_pos],le_rfl⟩ ha he
      exact Or.inr (h.resolve_right fun h' => he h'.2).1
    rcases hea with rfl|rfl
    · exact (hx.realized hA H.hk H.hm H.hd H.hQ H.hM H.h H.hp hb' hG H.hm' hδ ht hv' hl).mono
        fun _ h => Or.inl h
    · exact (hx.realized hA H.hk H.hm H.hd H.hQ H.hM H.h H.hp hb' hG H.hm' hδ ht hv' hl).mono
        fun _ h => Or.inr h
  have hp : ∀ᶠ b in towardAngle (θ-π), TipPairAt k Q ξ f g b := by
    obtain ⟨hb₀,hv₀⟩ := towardAngle_iff.mp (tendsto_id : Tendsto id (towardAngle (θ-π)) _)
    have hv₁ : Tendsto unitDirection (towardAngle (θ-π)) (𝓝 (phase (θ-(-π)))) := by
      rw [phase_sub,phase_neg_pi,← phase_pi,← phase_sub]
      exact hv₀
    filter_upwards [collision_off_root H.h H.hp hb₀,hw,hx.branch_analytic hA.holomorphic hb₀ hv₀,
      hx.branch_analytic hA.holomorphic hb₀ hv₁,hx.shift_transverse hA.holomorphic H.hk H.hp
        (root_exponent_simple k) hb₀ hv₀] with b hq hw' h₁ h₂ hs
    exact ⟨hq,h₁.1,h₂.1,hs.2,hw'⟩
  apply ((hx.antipodal_jump hA.holomorphic H.hk H.hp θ).comp hu).congr'
  filter_upwards [hu.eventually (towardAngle_eventually hp),hg,hf,hne] with i hi hG hF hn
  rw [H.actual_jump H.hm hi hG hF hn]
  rfl

end HeunSpectralTrees.Geometry
