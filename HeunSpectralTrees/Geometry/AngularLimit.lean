module

public import HeunSpectralTrees.Geometry.Phase
public import HeunSpectralTrees.Geometry.TerminalDirection
import Mathlib.Tactic.Linarith

/-! # Lifting an angle along a shortest ray -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t ξ : ℂ} {γ : ℝ → ℂ} {A : ℝ → ℝ}

theorem phase_limit_atTop (ha : ContinuousOn A (Ioi 0))
    {z : ℂ} (hz : ‖z‖ = 1) (he : Tendsto (fun r => phase (A r)) atTop (𝓝 z)) :
    ∃ b : ℝ, Tendsto A atTop (𝓝 b) ∧ phase b = z := by
  refine phase_limit ?_ (Ioi_mem_atTop _) ha hz he
  intro U hU
  obtain ⟨r,hr⟩ := mem_atTop_sets.mp hU
  exact ⟨Ici r,Ici_mem_atTop r,isPreconnected_Ici,fun s hs => hr s hs⟩

theorem phase_limit_atZero (ha : ContinuousOn A (Ioi 0))
    {z : ℂ} (hz : ‖z‖ = 1) (he : Tendsto (fun r => phase (A r)) (𝓝[>] 0) (𝓝 z)) :
    ∃ b : ℝ, Tendsto A (𝓝[>] 0) (𝓝 b) ∧ phase b = z := by
  refine phase_limit ?_ self_mem_nhdsWithin ha hz he
  intro U hU
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  exact ⟨Ioo 0 r,Ioo_mem_nhdsGT hr,isPreconnected_Ioo,h⟩

theorem IsShortestRay.exists_rayTurn (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hξ : ∀ s, γ s ≠ ξ) :
    ∃ d, RayTurn γ ξ d := by
  obtain ⟨B,hb,hf⟩ := phase_lift (convex_univ : Convex ℝ (univ : Set ℝ)) isOpen_univ
    univ_nonempty (hγ.2.1.sub continuous_const).continuousOn
    (fun s _ => sub_ne_zero.mpr (hξ s))
  obtain ⟨hn,ht,_⟩ := hγ.terminal_directions hk hd hQ hm
  obtain ⟨b,hl,_⟩ := phase_limit_atTop (hb.mono (subset_univ _)) hn
    ((ht ξ).congr' (Eventually.of_forall fun s => hf s (mem_univ s)))
  refine ⟨b-B 0,B,hb.mono (subset_univ _),fun s _ => hf s (mem_univ s),?_⟩
  rwa [show B 0 + (b - B 0) = b by ring]

theorem RayTurn.unique {d e : ℝ} (hd : RayTurn γ ξ d) (he : RayTurn γ ξ e) :
    d = e := by
  obtain ⟨B,hb,he₁,h₁⟩ := hd
  obtain ⟨C,hc,he₂,h₂⟩ := he
  have h : ∀ s ∈ Ici 0, phase (B s - C s) = 1 := by
    intro s hs
    rw [phase_sub,show phase (B s) = phase (C s) from (he₁ s hs).symm.trans (he₂ s hs)]
    exact div_self (Complex.exp_ne_zero _)
  have hx : B 0 + d - (C 0 + e) = B 0 - C 0 :=
    tendsto_nhds_unique_of_eventuallyEq (h₁.sub h₂) tendsto_const_nhds
      ((eventually_ge_atTop 0).mono fun s hs =>
        phase_const isPreconnected_Ici (hb.sub hc) h hs le_rfl)
  linarith

end HeunSpectralTrees.Geometry
