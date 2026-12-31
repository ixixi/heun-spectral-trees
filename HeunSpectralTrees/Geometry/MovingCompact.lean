module

public import HeunSpectralTrees.Geometry.MovingLimit
import Mathlib.Tactic.Linarith

/-! # Local compactness of marked rays with splitting roots -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {a : ℂ}

theorem isClosed_labelled_rays (hk : 0 < k)
    {S : Set ((Fin (k+1) → ℂ) × ℂ)} (hs : IsClosed S)
    (hm : ∀ p ∈ S, ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) :
    IsClosed {q : ((Fin (k+1) → ℂ) × ℂ) × (ℝ → ℂ) |
      q.1 ∈ S ∧ IsShortestRay k (rootPolynomial q.1.1) q.1.2 q.2} := by
  let R := {q : ((Fin (k+1) → ℂ) × ℂ) × (ℝ → ℂ) |
    q.1 ∈ S ∧ IsShortestRay k (rootPolynomial q.1.1) q.1.2 q.2}
  apply isClosed_of_closure_subset
  intro q hq
  have := mem_closure_iff_nhdsWithin_neBot.mp hq
  have hp := continuous_fst.continuousWithinAt (s := R) (x := q) |>.tendsto
  have hr : ∀ᶠ p in 𝓝[R] q, p ∈ R := self_mem_nhdsWithin
  have h₁ : q.1 ∈ S := hs.mem_of_tendsto hp (hr.mono fun _ h => h.1)
  exact ⟨h₁,isShortestRay_of_moving hk (hm _ h₁) ((continuous_fst.tendsto _).comp hp)
    ((continuous_snd.tendsto _).comp hp)
    continuous_snd.continuousWithinAt.tendsto (hr.mono fun _ h => h.2)⟩

theorem compact_labelled_rays (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial ξ).rootMultiplicity z < k) (a : ℂ) :
    ∃ δ > (0:ℝ), IsCompact {q : ((Fin (k+1) → ℂ) × ℂ) × (ℝ → ℂ) |
      q.1 ∈ closedBall (ξ,a) δ ∧ IsShortestRay k (rootPolynomial q.1.1) q.1.2 q.2} := by
  have hX := continuous_fst.tendsto (ξ,a)
  have ht := continuous_snd.tendsto (ξ,a)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp
    ((hX.eventually (eventually_multiplicity_lt hm)).and
      (moving_tip_cost hk hm hX ht zero_lt_one))
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  let S := closedBall (ξ,a) δ
  have hs (p) (hp : p ∈ S) : dist p (ξ,a) < r :=
    lt_of_le_of_lt hp (half_lt_self hr)
  have hclosed := isClosed_labelled_rays hk (isClosed_closedBall (x := (ξ,a)) (ε := δ))
    (fun p hp => (h (hs p hp)).1)
  have hc := (isCompact_closedBall (ξ,a) δ).prod
    (isCompact_univ_pi (fun s : ℝ => compact_metric_ball hk
      (natDegree_rootPolynomial ξ) (monic_rootPolynomial ξ) hm a a (1 + max 0 s)))
  refine ⟨δ,hδ,hc.of_isClosed_subset hclosed ?_⟩
  rintro ⟨p,γ⟩ ⟨hp,hγ⟩
  change IsShortestRay k (rootPolynomial p.1) p.2 γ at hγ
  refine ⟨hp,fun s _ => ?_⟩
  have hh : distanceTo k (rootPolynomial p.1) p.2 p.2 {γ s} = max 0 s := by
    rcases le_total 0 s with h₁|h₁
    · have hu := hγ.2.2.1 0 s le_rfl h₁
      simpa only [hγ.1 0 le_rfl,sub_zero,max_eq_right h₁] using hu
    · rw [hγ.1 s h₁,distanceTo_self,max_eq_left h₁]
  change distanceTo k (rootPolynomial ξ) a a {γ s} ≤ 1 + max 0 s
  linarith [(abs_le.mp ((h (hs p hp)).2 (γ s))).1]

theorem eventually_labelled_rays (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial ξ).rootMultiplicity z < k)
    {V : Set (((Fin (k+1) → ℂ) × ℂ) × (ℝ → ℂ))} (ho : IsOpen V)
    (h : ∀ γ, IsShortestRay k (rootPolynomial ξ) a γ → ((ξ,a),γ) ∈ V) :
    ∀ᶠ p in 𝓝 (ξ,a), ∀ γ, IsShortestRay k (rootPolynomial p.1) p.2 γ → (p,γ) ∈ V := by
  obtain ⟨δ,hδ,hc⟩ := compact_labelled_rays hk hm a
  let S := {q : ((Fin (k+1) → ℂ) × ℂ) × (ℝ → ℂ) |
    q.1 ∈ closedBall (ξ,a) δ ∧ IsShortestRay k (rootPolynomial q.1.1) q.1.2 q.2}
  have hs : IsClosed (Prod.fst '' (S ∩ Vᶜ)) :=
    ((hc.inter_right ho.isClosed_compl).image continuous_fst).isClosed
  have ha : (ξ,a) ∈ (Prod.fst '' (S ∩ Vᶜ))ᶜ := by
    rintro ⟨⟨p,γ⟩,⟨⟨_,hγ⟩,hv⟩,ht⟩
    change p = (ξ,a) at ht
    subst p
    exact hv (h _ hγ)
  filter_upwards [closedBall_mem_nhds (ξ,a) hδ,hs.isOpen_compl.mem_nhds ha] with p hp hu γ hγ
  by_contra hv
  exact hu ⟨(p,γ),⟨⟨hp,hγ⟩,hv⟩,rfl⟩

end HeunSpectralTrees.Geometry
