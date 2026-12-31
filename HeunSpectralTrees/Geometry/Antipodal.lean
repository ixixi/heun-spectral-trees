module

public import HeunSpectralTrees.Geometry.SignedCollision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The antipodal exception and the direction of ties at a single-ray root -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open scoped Real

theorem phase_endpoint {a b : ℝ} (ha : a ∈ Icc (-π) π) (hb : b ∈ Icc (-π) π)
    (he : phase a = phase b) (hne : a ≠ b) :
    a = -π ∧ b = π ∨ b = -π ∧ a = π := by
  have h₁ : a = π ∨ b = π := by
    by_contra! h
    exact hne (Circle.exp_injOn_Ico (show π-(-π) ≤ 2*π by linarith)
      ⟨ha.1,lt_of_le_of_ne ha.2 h.1⟩ ⟨hb.1,lt_of_le_of_ne hb.2 h.2⟩ (Subtype.ext he))
  have h₂ : a = -π ∨ b = -π := by
    by_contra! h
    exact hne (Circle.exp_injOn_Ioc (show π-(-π) ≤ 2*π by linarith)
      ⟨lt_of_le_of_ne ha.1 h.1.symm,ha.2⟩ ⟨lt_of_le_of_ne hb.1 h.2.symm,hb.2⟩ (Subtype.ext he))
  rcases h₁ with rfl|rfl <;> rcases h₂ with h|h
  · linarith [Real.pi_pos]
  · exact Or.inr ⟨h,rfl⟩
  · exact Or.inl ⟨h,rfl⟩
  · linarith [Real.pi_pos]

theorem collision_unit_limit (L : Ultrafilter ι) (hb : Tendsto u L (𝓝[≠] 0)) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ Tendsto (fun i => unitDirection (u i)) L (𝓝 v) := by
  have hu : ∀ᶠ i in L, unitDirection (u i) ∈ sphere (0:ℂ) 1 := by
    filter_upwards [hb.eventually self_mem_nhdsWithin] with i hi
    rw [mem_sphere,dist_zero_right,← phase_arg hi,phase_one]
  obtain ⟨v,hv,hv'⟩ := (isCompact_sphere (0:ℂ) 1).ultrafilter_le_nhds
    (L.map (fun i => unitDirection (u i))) (le_principal_iff.mpr hu)
  rw [mem_sphere,dist_zero_right] at hv
  exact ⟨v,hv,hv'⟩

theorem SignedLimit.antipodal [l.NeBot] (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    {F : ι → ℝ → ℂ} (hf : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (F i))
    (hi : ∀ᶠ i in l, G i ≠ F i)
    {γ' : ℝ → ℂ} {a b : ℝ} {v : ℂ} (hv : v ≠ 0)
    (h₁ : SignedLimit k m P ξ l u G δ γ a v)
    (h₂ : SignedLimit k m P ξ l u F δ γ' b v) :
    v = -initialDirection ξ δ ∧ (a = -π ∧ b = π ∨ b = -π ∧ a = π) := by
  have ha : a ≠ b := by
    intro he
    subst b
    obtain ⟨i,hne,heq⟩ := (hi.and (SignedLimit.eq_of_same_angle hk hd hQ hM h hp hb hg hf h₁ h₂)).exists
    exact hne heq
  have he := mul_left_cancel₀ hv (h₁.2.2.2.1.symm.trans h₂.2.2.2.1)
  have he' := phase_endpoint h₁.2.2.1 h₂.2.2.1 he ha
  refine ⟨?_,he'⟩
  rw [h₁.2.2.2.1]
  rcases he' with h|h
  · rw [h.1,phase_neg_pi,mul_neg_one,neg_neg]
  · rw [h.2,phase_pi,mul_neg_one,neg_neg]

theorem one_ray_tie_limit (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hm' : 0 < m)
    (hδ : IsShortestRay k Q ξ δ) (h₀ : ¬ IsTie k Q ξ)
    (hb : Tendsto u l (𝓝[≠] 0)) (ht : ∀ᶠ i in l, IsTie k Q (ξ+u i)) :
    Tendsto (fun i => unitDirection (u i)) l (𝓝 (-initialDirection ξ δ)) := by
  classical
  choose! G F hg hf hi using (show ∀ i, IsTie k Q (ξ+u i) →
    ∃ γ δ, IsShortestRay k Q (ξ+u i) γ ∧ IsShortestRay k Q (ξ+u i) δ ∧ γ ≠ δ from fun _ he => he)
  rw [Filter.tendsto_iff_ultrafilter]
  intro L hL
  have hu := hb.mono_left hL
  obtain ⟨v,hv,hv'⟩ := collision_unit_limit L hu
  have hG := (ht.filter_mono hL).mono hg
  have hF := (ht.filter_mono hL).mono hf
  obtain ⟨δ₁,γ,a,h₁,_,ha⟩ := signed_limit_exists L hk hm hd hQ hM h hp hm' hu hG hv'
  obtain ⟨δ₂,γ',b,h₂,_,hb'⟩ := signed_limit_exists L hk hm hd hQ hM h hp hm' hu hF hv'
  have he (η) (hη : IsShortestRay k Q ξ η) : η = δ :=
    by_contra fun hne => h₀ ⟨η,δ,hη,hδ,hne⟩
  rw [he _ h₁] at ha
  rw [he _ h₂] at hb'
  rw [← (SignedLimit.antipodal hk hd hQ hM h hp hu hG hF ((ht.filter_mono hL).mono hi)
    (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)) ha hb').1]
  exact hv'

end HeunSpectralTrees.Geometry
