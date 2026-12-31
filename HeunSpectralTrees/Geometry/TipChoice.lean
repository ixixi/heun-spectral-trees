module

public import HeunSpectralTrees.Geometry.Bisector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two possible winning signs at each limiting bisector -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Planar
open scoped Real
variable {d : ℕ} {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ} {v : ℂ} {a : ℝ}

theorem RootInput.bisector_choice (H : RootInput k m Q P ξ) (ho : TipOrder k Q ξ d Γ α β)
    (i : Fin d) (p : ℂ → (ℝ → ℂ) → Prop)
    (hh : ∀ (L : Ultrafilter ℂ) (G : ℂ → ℝ → ℂ),
      Tendsto id L (𝓝[≠] (0:ℂ)) → Tendsto unitDirection L (𝓝 (phase (tipMiddle α i))) →
      (∀ᶠ b in L, IsShortestRay k Q (ξ+b) (G b)) → ∀ γ,
      (SignedLimit k m P ξ L id G (Γ i).val γ (-tipRadius α i) (phase (tipMiddle α i)) ∨
        SignedLimit k m P ξ L id G (Γ (nextFin i)).val γ (tipRadius α i) (phase (tipMiddle α i))) →
      ∀ᶠ b in L, p b (G b)) :
    ∀ᶠ b in towardAngle (tipMiddle α i), ∀ δ, IsShortestRay k Q (ξ+b) δ → p b δ := by
  classical
  by_contra h
  obtain ⟨L,hL,hbad⟩ := bad_ultrafilter h
  simp only [not_forall] at hbad
  obtain ⟨S,hS,hg⟩ := Filter.eventually_iff_exists_mem.mp hbad
  choose! G hG using fun b hb => hg b hb
  have h₀ : ∀ᶠ b in L, b ∈ S := hS
  have h₁ := h₀.mono fun b hb => (hG b hb).1
  obtain ⟨hb,hv⟩ := towardAngle_iff.mp (show Tendsto id L (towardAngle (tipMiddle α i)) from hL)
  obtain ⟨δ,γ,a,hn,hl⟩ := H.nearest L hb h₁ hv
  have h₂ := hh L G hb hv h₁ γ
  have h₃ : ∀ᶠ b in L, p b (G b) := by
    apply h₂
    rcases (ho.nearest_iff i H.hk H.hd H.hQ H.hM).mp hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl hl
    · exact Or.inr hl
  obtain ⟨b,hb',he⟩ := (h₀.and h₃).exists
  exact (hG b hb').2 he

theorem SignedLimit.departure_neg (H : RootInput k m Q P ξ)
    (hl : SignedLimit k m P ξ l u G δ γ a v) (ha : a < 0) :
    ∀ᶠ j in l, departureSide ξ (u j) (G j) < 0 :=
  ((Complex.continuous_im.tendsto _).comp hl.2.2.2.2.2.2).eventually_lt_const
    ((phase_side H.hk H.hm H.hm' hl.2.2.1).2 ha)

theorem SignedLimit.departure_pos (H : RootInput k m Q P ξ)
    (hl : SignedLimit k m P ξ l u G δ γ a v) (ha : 0 < a) :
    ∀ᶠ j in l, 0 < departureSide ξ (u j) (G j) :=
  ((Complex.continuous_im.tendsto _).comp hl.2.2.2.2.2.2).eventually_const_lt
    ((phase_side H.hk H.hm H.hm' hl.2.2.1).1 ha)

theorem RootInput.no_zero_side (H : RootInput k m Q P ξ) (ho : TipOrder k Q ξ d Γ α β)
    (i : Fin d) :
    ∀ᶠ b in towardAngle (tipMiddle α i), Q.eval (ξ+b) ≠ 0 ∧
      ∀ δ, IsShortestRay k Q (ξ+b) δ → departureSide ξ b δ ≠ 0 := by
  refine (collision_off_root (u := id) H.h H.hp (show Tendsto id (towardAngle (tipMiddle α i)) (𝓝[≠] (0:ℂ)
     ) from tendsto_id.mono_left inf_le_left)).and (H.bisector_choice ho i _ ?_)
  intro L G hb hv hg γ hl
  have ha := (ho.departures.radius i).1
  rcases hl with hl|hl
  · exact (hl.departure_neg H (neg_neg_of_pos ha)).mono fun _ h => h.ne
  · exact (hl.departure_pos H ha).mono fun _ h => h.ne'

end HeunSpectralTrees.Geometry
