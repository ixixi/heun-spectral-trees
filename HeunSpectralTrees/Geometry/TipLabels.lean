module

public import HeunSpectralTrees.Geometry.RootChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite index set of all signed lifts above a fixed angular limit -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Planar
open scoped Real
variable {d : ℕ} {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ} {v : ℂ} {a : ℝ}

open Selection
variable {f g : ℂ → ℂ} {b : ℂ}

variable {θ ε R x : ℝ} {F G₀ : ℂ}

def permittedLifts (k : ℕ) (Q : Polynomial ℂ) (ξ v : ℂ) : Set ((ℝ → ℂ) × ℝ) :=
  {p | IsShortestRay k Q ξ p.1 ∧ p.2 ∈ Icc (-π) π ∧ initialDirection ξ p.1 = v * phase p.2}

abbrev TipLabel (k : ℕ) (Q : Polynomial ℂ) (ξ v : ℂ) := ↥(permittedLifts k Q ξ v)

theorem RootInput.finite_lifts (H : RootInput k m Q P ξ) (hv : v ≠ 0) :
    Finite (TipLabel k Q ξ v) := by
  have : Finite (LocalRay k Q ξ) := (all_shortestRay_count H.hk H.hd H.hQ H.hM ξ).2.1
  let f : TipLabel k Q ξ v → LocalRay k Q ξ × Bool :=
    fun p => (⟨p.val.1,p.property.1⟩,decide (p.val.2 = π))
  apply Finite.of_injective f
  intro i j he
  have he₁ : i.val.1 = j.val.1 := congrArg (fun p => p.1.val) he
  have he₂ : phase i.val.2 = phase j.val.2 := by
    apply mul_left_cancel₀ hv
    rw [← i.property.2.2,← j.property.2.2,he₁]
  have he₃ : decide (i.val.2 = π) = decide (j.val.2 = π) := congrArg Prod.snd he
  apply Subtype.ext
  refine Prod.ext he₁ ?_
  by_contra hne
  rcases phase_endpoint i.property.2.1 j.property.2.1 he₂ hne with h|h
  · simp [h.1,h.2,show -π ≠ π by linarith [Real.pi_pos]] at he₃
  · simp [h.1,h.2,show -π ≠ π by linarith [Real.pi_pos]] at he₃

theorem RootInput.toward_winner (H : RootInput k m Q P ξ)
    {p : ℂ → (ℝ → ℂ) → Prop}
    (hh : ∀ (L : Ultrafilter ℂ) (G : ℂ → ℝ → ℂ),
      Tendsto id L (𝓝[≠] (0:ℂ)) → Tendsto unitDirection L (𝓝 (phase θ)) →
      (∀ᶠ b in L, IsShortestRay k Q (ξ+b) (G b)) → ∀ δ γ a,
      TipNearest k Q ξ (phase θ) δ a →
      SignedLimit k m P ξ L id G δ γ a (phase θ) → ∀ᶠ b in L, p b (G b)) :
    ∀ᶠ b in towardAngle θ, ∀ δ, IsShortestRay k Q (ξ+b) δ → p b δ := by
  classical
  by_contra h
  obtain ⟨L,hL,hbad⟩ := bad_ultrafilter h
  simp only [not_forall] at hbad
  obtain ⟨S,hS,hg⟩ := Filter.eventually_iff_exists_mem.mp hbad
  choose! G hG using fun b hb => hg b hb
  have h₀ : ∀ᶠ b in L, b ∈ S := hS
  have h₁ := h₀.mono fun b hb => (hG b hb).1
  obtain ⟨hb,hv⟩ := towardAngle_iff.mp (show Tendsto id L (towardAngle θ) from hL)
  obtain ⟨δ,γ,a,hn,hl⟩ := H.nearest L hb h₁ hv
  obtain ⟨b,hb',he⟩ := (h₀.and (hh L G hb hv h₁ δ γ a hn hl)).exists
  exact (hG b hb').2 he

end HeunSpectralTrees.Geometry
