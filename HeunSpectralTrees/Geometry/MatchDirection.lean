module

public import HeunSpectralTrees.Geometry.Match
public import HeunSpectralTrees.Geometry.IntermediatePhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signed angle at infinity matches the outer departure -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


theorem collision_direction [l.NeBot] (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hm' : 0 < m) (hγ : Tendsto (fun i => innerRay k m P ξ (u i) (G i)) l (𝓝 γ))
    (hδ : IsShortestRay k Q ξ δ) (hG : Tendsto G l (𝓝 δ))
    {v d : ℂ} (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 v))
    (hd₀ : Tendsto (fun s => unitDirection (δ s-ξ)) (𝓝[>] 0) (𝓝 d))
    {a : ℝ} (ha : Tendsto (fun s => (γ s).arg) atTop (𝓝 a)) :
    d = v * phase a := by
  have hγ' := innerRay_limit hk hm hQ.ne_zero hM h hp hb hg hγ
  have he := continuous_phase.continuousAt.tendsto.comp ha
  have hu : Tendsto (fun s => unitDirection (γ s)) atTop (𝓝 (phase a)) :=
    he.congr' ((eventually_gt_atTop 0).mono fun _ hs =>
      phase_arg (inner_nonzero hk hm hm' hγ' hs))
  have hσ : ∀ᶠ i in l, 0 < collisionScale k m P ξ (u i) :=
    (hb.eventually self_mem_nhdsWithin).mono fun i hi => collisionScale_pos k m hp hi
  have h₀ := (collisionScale_zero hk hm P ξ).comp (tendsto_nhds_of_tendsto_nhdsWithin hb)
  have hn : m + (k+1-m) = k+1 := by omega
  have hpw := intermediate_phase hk hm hd hQ hM h hp hb hg hm' hγ hn
  refine match_intermediate (F := fun i s => unitDirection (G i s-ξ))
    (show 0 < k+1-m by omega) hσ h₀ ?_ hpw ?_ ?_ hd₀ (hu.const_mul v)
  · filter_upwards [hg] with i hi s hs
    apply unitDirection_tendsto ((hi.2.1.continuousAt.continuousWithinAt (s := Ioi 0) (x := s)).tendsto.sub_const ξ)
    intro h₁
    apply (hi.regular hk hd hM hs).2
    rw [sub_eq_zero.mp h₁,factor_eval h,sub_self,zero_pow hm'.ne',zero_mul]
  · intro s hs
    exact unitDirection_tendsto ((tendsto_pi_nhds.mp hG s).sub_const ξ)
      (sub_ne_zero.mpr (hδ.regular hk hd hM hs).1)
  · intro M hM'
    have hw := unitDirection_tendsto (tendsto_pi_nhds.mp hγ M)
      (inner_nonzero hk hm hm' hγ' hM')
    apply (hv.mul hw).congr'
    filter_upwards [hb.eventually self_mem_nhdsWithin] with i hn'
    rw [← unitDirection_mul,innerRay,mul_div_cancel₀ _ (show u i ≠ 0 from hn')]

theorem signed_collision_angle [l.NeBot] (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hm' : 0 < m) (hγ : Tendsto (fun i => innerRay k m P ξ (u i) (G i)) l (𝓝 γ))
    (hδ : IsShortestRay k Q ξ δ) (hG : Tendsto G l (𝓝 δ))
    {v d : ℂ} (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 v))
    (hd₀ : Tendsto (fun s => unitDirection (δ s-ξ)) (𝓝[>] 0) (𝓝 d)) :
    ∃ a ∈ Icc (-Real.pi) Real.pi, d = v * phase a ∧
      Tendsto (fun s => (γ s).arg) atTop (𝓝 a) ∧
      Tendsto (fun s => (γ s-1).arg) (𝓝[>] 0)
        (𝓝 (collisionExponent k m * a / coneExponent k)) := by
  obtain ⟨a,ha,h₁,h₂⟩ := signed_inner_angle hk hm hm'
    (innerRay_limit hk hm hQ.ne_zero hM h hp hb hg hγ)
  exact ⟨a,ha,collision_direction hk hm hd hQ hM h hp hb hg hm' hγ hδ hG hv hd₀ h₁,h₁,h₂⟩

end HeunSpectralTrees.Geometry
