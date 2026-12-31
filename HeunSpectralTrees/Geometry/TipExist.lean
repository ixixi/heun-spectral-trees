module

public import HeunSpectralTrees.Geometry.TipChoice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A tie on every sufficiently small circular arc about each bisector -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Planar
open scoped Real
variable {d : ℕ} {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ} {v : ℂ} {a : ℝ}

theorem RootInput.side_at_angle (H : RootInput k m Q P ξ) (ho : TipOrder k Q ξ d Γ α β)
    (i : Fin d) {τ : ℝ} (hτ : |τ| < tipRadius α i) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, let b := (x:ℂ)*phase (tipMiddle α i + τ)
      ∀ δ, IsShortestRay k Q (ξ+b) δ →
        (0 < τ → 0 < departureSide ξ b δ) ∧ (τ < 0 → departureSide ξ b δ < 0) := by
  have h := polar_limit (tendsto_id : Tendsto id (𝓝[>] (0:ℝ)) (𝓝[>] 0))
    (tendsto_const_nhds (x := tipMiddle α i + τ))
  exact H.side ho i hτ (towardAngle_iff.mp h).1 (towardAngle_iff.mp h).2

theorem RootInput.tie_exists (H : RootInput k m Q P ξ) (ho : TipOrder k Q ξ d Γ α β)
    (i : Fin d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, ∃ τ ∈ Ioo (-ε) ε, IsTie k Q (ξ+(x:ℂ)*phase (tipMiddle α i + τ)) := by
  obtain ⟨r,hr,he⟩ := sector_extract (H.no_zero_side ho i)
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hε (lt_min hr (ho.departures.radius i).1))
  rw [lt_min_iff,lt_min_iff] at ha'
  filter_upwards [Ioo_mem_nhdsGT hr,H.side_at_angle ho i (τ := a) (by rw [abs_of_pos ha]; exact ha'.2.2),
    H.side_at_angle ho i (τ := -a) (by rw [abs_neg,abs_of_pos ha]; exact ha'.2.2)] with x hx h₁ h₂
  by_contra! hn
  choose G hg using fun z => (exists_shortestRay H.hk H.hd H.hQ H.hM z).imp (fun _ h => h.1)
  let b := fun τ : ℝ => (x:ℂ)*phase (tipMiddle α i + τ)
  let z := fun τ => ξ+b τ
  let f := fun τ => departureSide ξ (b τ) (G (z τ))
  have hs (τ : ℝ) (ht : τ ∈ Icc (-a) a) : Q.eval (z τ) ≠ 0 ∧ f τ ≠ 0 := by
    have ht' := he x hx τ ⟨by linarith [ht.1,ha'.2.1],by linarith [ht.2,ha'.2.1]⟩
    exact ⟨ht'.1,ht'.2 _ (hg (z τ))⟩
  have hc : ContinuousOn f (Icc (-a) a) := by
    intro τ ht
    have hz : Continuous z := continuous_const.add
      (continuous_const.mul (continuous_phase.comp (continuous_const.add continuous_id)))
    have hu := continuousAt_initial H hg (hs τ ht).1
      (hn τ ⟨by linarith [ht.1,ha'.1],by linarith [ht.2,ha'.1]⟩)
    have hb : Continuous (fun τ => unitDirection (b τ)) := by
      simp only [b,polar_direction hx.1]
      exact continuous_phase.comp (continuous_const.add continuous_id)
    have hb' : unitDirection (b τ) ≠ 0 := by unfold b; rw [polar_direction hx.1]; exact phase_ne _
    exact (Complex.continuous_im.continuousAt.comp
      ((hu.comp hz.continuousAt).div hb.continuousAt hb')).continuousWithinAt
  have hp : 0 < f a := (h₁ _ (hg _)).1 ha
  have hm : f (-a) < 0 := (h₂ _ (hg _)).2 (neg_neg_of_pos ha)
  obtain ⟨τ,hτ,hz⟩ := intermediate_value_Icc (show -a ≤ a by linarith) hc
    (show (0:ℝ) ∈ Icc (f (-a)) (f a) from ⟨hm.le,hp.le⟩)
  exact (hs τ hτ).2 hz

end HeunSpectralTrees.Geometry
