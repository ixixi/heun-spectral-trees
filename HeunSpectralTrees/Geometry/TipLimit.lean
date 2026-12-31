module

public import HeunSpectralTrees.Geometry.Antipodal
public import HeunSpectralTrees.Geometry.Nearest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Angular concentration of ties at the bisectors -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Planar
open scoped Real
variable {d : ℕ} {Γ : Fin d ≃ LocalRay k Q ξ} {α β : ℕ → ℝ} {v : ℂ} {a : ℝ}

structure RootInput (k m : ℕ) (Q P : Polynomial ℂ) (ξ : ℂ) : Prop where
  hk : 0 < k
  hm : m < k
  hd : Q.natDegree = k+1
  hQ : Q.Monic
  hM : ∀ z, Q.rootMultiplicity z < k
  h : Q = (X-C ξ)^m * P
  hp : P.eval ξ ≠ 0
  hm' : 0 < m

theorem RootInput.nearest (H : RootInput k m Q P ξ)
    (L : Ultrafilter ι) (hb : Tendsto u L (𝓝[≠] 0))
    (hg : ∀ᶠ i in L, IsShortestRay k Q (ξ+u i) (G i))
    (hv : Tendsto (fun i => unitDirection (u i)) L (𝓝 v)) :
    ∃ δ γ a, TipNearest k Q ξ v δ a ∧ SignedLimit k m P ξ L u G δ γ a v := by
  obtain ⟨δ,γ,a,hδ,_,hl⟩ := signed_limit_exists L H.hk H.hm H.hd H.hQ H.hM H.h H.hp H.hm' hb hg hv
  exact ⟨δ,γ,a,hl.nearest H.hk H.hm H.hd H.hQ H.hM H.h H.hp hb hg H.hm' hδ hv,hl⟩

theorem bad_ultrafilter {p : ι → Prop} (h : ¬ ∀ᶠ i in l, p i) :
    ∃ L : Ultrafilter ι, ↑L ≤ l ∧ ∀ᶠ i in L, ¬ p i := by
  have hh := frequently_iff_neBot.mp (not_eventually.mp h)
  obtain ⟨L,hL⟩ := Ultrafilter.exists_le (l ⊓ principal {i | ¬ p i})
  exact ⟨L,(le_inf_iff.mp hL).1,le_principal_iff.mp (le_inf_iff.mp hL).2⟩

theorem RootInput.tie_limit (H : RootInput k m Q P ξ) (ho : TipOrder k Q ξ d Γ α β)
    (L : Ultrafilter ι) (hb : Tendsto u L (𝓝[≠] 0))
    (ht : ∀ᶠ i in L, IsTie k Q (ξ+u i)) :
    ∃ i : Fin d, Tendsto (fun j => unitDirection (u j)) L (𝓝 (phase (tipMiddle α i))) := by
  classical
  choose! G F hg hf hi using (show ∀ i, IsTie k Q (ξ+u i) →
    ∃ γ δ, IsShortestRay k Q (ξ+u i) γ ∧ IsShortestRay k Q (ξ+u i) δ ∧ γ ≠ δ from fun _ he => he)
  obtain ⟨v,_,hv⟩ := collision_unit_limit L hb
  have hG := ht.mono hg
  have hF := ht.mono hf
  obtain ⟨δ₁,γ,a,h₁,ha⟩ := H.nearest L hb hG hv
  obtain ⟨δ₂,γ',b,h₂,hb'⟩ := H.nearest L hb hF hv
  have hne : a ≠ b := by
    rintro rfl
    have he := SignedLimit.eq_of_same_angle H.hk H.hd H.hQ H.hM H.h H.hp hb hG hF ha hb'
    obtain ⟨i,h₃,h₄⟩ := (ht.and he).exists
    exact hi i h₃ h₄
  obtain ⟨i,rfl,_⟩ := ho.two_nearest h₁ h₂ hne
  exact ⟨i,hv⟩

theorem RootInput.tie_cover (H : RootInput k m Q P ξ) (ho : TipOrder k Q ξ d Γ α β)
    (p : Fin d → ℂ → Prop)
    (hh : ∀ i, ∀ (L : Ultrafilter ℂ), Tendsto id L (𝓝[≠] (0:ℂ)) →
      Tendsto unitDirection L (𝓝 (phase (tipMiddle α i))) → ∀ᶠ b in L, p i b) :
    ∀ᶠ b in 𝓝[≠] (0:ℂ), IsTie k Q (ξ+b) → ∃ i, p i b := by
  by_contra h
  obtain ⟨L,hL,hbad⟩ := bad_ultrafilter h
  simp only [not_forall,not_exists] at hbad
  obtain ⟨i,hv⟩ := H.tie_limit ho L (u := id) hL (hbad.mono fun _ hi => hi.1)
  obtain ⟨b,hb,hb'⟩ := (hbad.and (hh i L hL hv)).exists
  exact hb.2 i hb'

end HeunSpectralTrees.Geometry
