module

public import HeunSpectralTrees.Geometry.DirectionLabels
public import HeunSpectralTrees.Geometry.MatchDirection
public import HeunSpectralTrees.Geometry.InnerDirection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous limits of a shortest ray on the two scales -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


theorem outerRay_compact (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k) (L : Ultrafilter ι)
    (hb : Tendsto u L (𝓝[≠] 0)) (hg : ∀ᶠ i in L, IsShortestRay k Q (ξ+u i) (G i)) :
    ∃ δ, IsShortestRay k Q ξ δ ∧ Tendsto G L (𝓝 δ) := by
  obtain ⟨r,hr,hc⟩ := compact_ray_family hk hd hQ hM ξ
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin hb).const_add ξ
  rw [add_zero] at ht
  let f := fun i => (ξ+u i,G i)
  obtain ⟨p,_,hu⟩ := hc.ultrafilter_le_nhds (L.map f)
    (le_principal_iff.mpr ((ht.eventually (closedBall_mem_nhds ξ hr)).and hg))
  have h₁ : Tendsto f L (𝓝 p) := hu
  have h₂ : Tendsto G L (𝓝 p.2) := (continuous_snd.tendsto p).comp h₁
  exact ⟨p.2,isShortestRay_of_tendsto hk hd hQ hM ht h₂ hg,h₂⟩

theorem collision_off_root (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0)) : ∀ᶠ i in l, Q.eval (ξ+u i) ≠ 0 := by
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin hb).const_add ξ
  rw [add_zero] at ht
  filter_upwards [hb.eventually self_mem_nhdsWithin,
    (P.continuous.continuousAt.tendsto.comp ht).eventually_ne hp] with i hi hu
  rw [factor_eval h,add_sub_cancel_left]
  exact mul_ne_zero (pow_ne_zero _ hi) hu

def SignedLimit (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ) (l : Filter ι) (u : ι → ℂ)
    (G : ι → ℝ → ℂ) (δ γ : ℝ → ℂ) (a : ℝ) (v : ℂ) : Prop :=
  Tendsto G l (𝓝 δ) ∧
  Tendsto (fun i => innerRay k m P ξ (u i) (G i)) l (𝓝 γ) ∧
  a ∈ Icc (-Real.pi) Real.pi ∧ initialDirection ξ δ = v * phase a ∧
  Tendsto (fun s => (γ s).arg) atTop (𝓝 a) ∧
  Tendsto (fun s => (γ s-1).arg) (𝓝[>] 0)
    (𝓝 (collisionExponent k m * a / coneExponent k)) ∧
  Tendsto (fun i => initialDirection (ξ+u i) (G i) / unitDirection (u i)) l
    (𝓝 (phase (collisionExponent k m * a / coneExponent k)))

theorem signed_limit_exists (L : Ultrafilter ι) (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hm' : 0 < m) (hb : Tendsto u L (𝓝[≠] 0))
    (hg : ∀ᶠ i in L, IsShortestRay k Q (ξ+u i) (G i))
    {v : ℂ} (hv : Tendsto (fun i => unitDirection (u i)) L (𝓝 v)) :
    ∃ δ γ a, IsShortestRay k Q ξ δ ∧ IsGeodesicRay k (X^m) 1 γ ∧
      SignedLimit k m P ξ L u G δ γ a v := by
  obtain ⟨δ,hδ,hG⟩ := outerRay_compact hk hd hQ hM L hb hg
  obtain ⟨γ,hγ⟩ := innerRay_compact hk hm hQ.ne_zero hM h hp L hb hg
  have hγ' := innerRay_limit hk hm hQ.ne_zero hM h hp hb hg hγ
  obtain ⟨a,ha,he,h₁,h₂⟩ := signed_collision_angle hk hm hd hQ hM h hp hb hg hm'
    hγ hδ hG hv (hδ.initial_direction hk hd hQ hM)
  refine ⟨δ,γ,a,hδ,hγ',hG,hγ,ha,he,h₁,h₂,?_⟩
  refine inner_initial_direction hk hm hd hQ hM h hp hb hg hγ
    (hg.mono fun _ hi => hi.initial_direction hk hd hQ hM) ?_
  apply (continuous_phase.continuousAt.tendsto.comp h₂).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact phase_arg (sub_ne_zero.mpr (hγ'.regular hk (pow_ne_zero _ X_ne_zero)
    (inner_multiplicity hm) hs).1)

theorem SignedLimit.eq_of_same_angle (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    {F : ι → ℝ → ℂ} (hf : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (F i))
    {δ' γ' : ℝ → ℂ} {a : ℝ} {v : ℂ}
    (h₁ : SignedLimit k m P ξ l u G δ γ a v)
    (h₂ : SignedLimit k m P ξ l u F δ' γ' a v) : G =ᶠ[l] F :=
  rotating_labels_equal hk hd hQ hM (phase_ne _) hg hf (collision_off_root h hp hb)
    h₁.2.2.2.2.2.2 h₂.2.2.2.2.2.2

end HeunSpectralTrees.Geometry
