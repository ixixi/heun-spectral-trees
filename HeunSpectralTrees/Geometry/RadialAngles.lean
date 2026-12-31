module

public import HeunSpectralTrees.Geometry.CrossWidth
import Mathlib.Tactic.Linarith

/-! # Radial angles of a shortest ray -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology Real

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ δ : ℝ → ℂ} {a b c d : ℝ}

def RadialAngles (γ : ℝ → ℂ) (t : ℂ) (a b : ℝ) : Prop :=
  ∃ A : ℝ → ℝ, ContinuousOn A (Ioi 0) ∧
    (∀ s > 0, unitDirection (γ s - t) = phase (A s)) ∧
    Tendsto A (𝓝[>] 0) (𝓝 a) ∧ Tendsto A atTop (𝓝 b)

theorem phase_inj_of_Ioo (ha : a ∈ Ioo 0 (2*π)) (hb : b ∈ Ioo 0 (2*π))
    (h : phase a = phase b) : a = b :=
  Circle.exp_injOn_Ico (show 2*π - 0 ≤ 2*π by simp)
    ⟨ha.1.le,ha.2⟩ ⟨hb.1.le,hb.2⟩ (Subtype.ext h)

theorem IsShortestRay.radial_angles (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (ha : Tendsto (fun s => unitDirection (γ s-t)) (𝓝[>] 0) (𝓝 (phase a))) :
    ∃ b, RadialAngles γ t a b := by
  obtain ⟨A,hA,h⟩ := phase_lift (convex_Ioi (0:ℝ)) isOpen_Ioi nonempty_Ioi
    (hγ.2.1.sub continuous_const).continuousOn
    (fun s hs => sub_ne_zero.mpr (hγ.regular hk hd hm hs).1)
  simp only [Pi.sub_apply] at h
  obtain ⟨u,hu,he⟩ := phase_limit_atZero hA (phase_one a)
    (ha.congr' ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0<s from self_mem_nhdsWithin).mono fun s hs => h s hs))
  obtain ⟨hn,hv,_⟩ := hγ.terminal_directions hk hd hQ hm
  obtain ⟨v,hw,_⟩ := phase_limit_atTop hA hn
    ((hv t).congr' ((eventually_gt_atTop 0).mono fun s hs => h s hs))
  refine ⟨v+(a-u),fun s => A s+(a-u),hA.add continuousOn_const,?_,?_,hw.add_const _⟩
  · intro s hs
    rw [h s hs,phase_add,phase_sub,he,div_self (phase_ne _),mul_one]
  · simpa only [show u+(a-u) = a by ring] using hu.add_const (a-u)

theorem RadialAngles.initial (h : RadialAngles γ t a b) :
    Tendsto (fun s => unitDirection (γ s-t)) (𝓝[>] 0) (𝓝 (phase a)) := by
  obtain ⟨A,_,hA,ha,_⟩ := h
  refine (continuous_phase.continuousAt.tendsto.comp ha).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hA s hs).symm

theorem RadialAngles.terminal (h : RadialAngles γ t a b) (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k) :
    phase b = terminalDirection γ := by
  obtain ⟨A,_,hA,_,hb⟩ := h
  exact tendsto_nhds_unique_of_eventuallyEq (continuous_phase.continuousAt.tendsto.comp hb)
    ((hγ.terminal_directions hk hd hQ hm).2.1 t)
    ((eventually_gt_atTop 0).mono (fun s hs => (hA s hs).symm))

theorem RadialAngles.shift (h : RadialAngles γ t a b) (he : phase a = phase c) :
    RadialAngles γ t c (b+(c-a)) := by
  obtain ⟨A,hA,h,ha,hb⟩ := h
  refine ⟨fun s => A s+(c-a),hA.add continuousOn_const,?_,?_,hb.add_const _⟩
  · intro s hs
    rw [h s hs,phase_add,phase_sub,he,div_self (phase_ne _),mul_one]
  · simpa only [show a+(c-a) = c by ring] using ha.add_const (c-a)

end HeunSpectralTrees.Geometry
