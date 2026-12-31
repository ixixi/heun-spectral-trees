module

public import HeunSpectralTrees.Geometry.MatchedAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One common expansion for all signed lifts and all approaching rays -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B M K a : ℝ} {V R : AnnularPair → ℂ} {A D C F : ℂ → ℂ}
    {b L v : ℂ}

structure RootExpansion (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ) (V R : AnnularPair → ℂ)
    (ρ r : ℝ) (D C : ℂ → ℂ) : Prop where
  outer_pos : 0 < ρ
  inner_gt : 1 < r
  domain : AnnularDomain k m (collisionUnit k P ξ) V R ρ r
  defect : MatchedDefect k m (collisionUnit k P ξ) D C
  overlap : ∀ᶠ K : ℝ in atTop, ∀ᶠ b in 𝓝 (0:ℂ),
    MatchesInterior k m (collisionUnit k P ξ) V R D C r K b

theorem root_expansion (hk : 0 < k) (hm : m < k) (hm' : 0 < m) (hp : P.eval ξ ≠ 0) :
    ∃ V R ρ r D C, RootExpansion k m P ξ V R ρ r D C := by
  have hα : collisionExponent k m ≤ 1 := by
    unfold collisionExponent
    have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm'
    nlinarith [show 0 < 1/(k:ℝ) by positivity]
  have hh := collisionUnit_analytic k hp
  obtain ⟨V,R,hn⟩ := normalized_annulus hk hm hα hh
  obtain ⟨ρ,hρ,r,hr,ha⟩ := hn.domain
  obtain ⟨D,C,hd,hmatch⟩ := hn.match_interior hk hh hρ hr ha
  exact ⟨V,R,ρ,r,D,C,hρ,hr,ha,hd,hmatch⟩

theorem RootExpansion.realized [l.NeBot]
    (hx : RootExpansion k m P ξ V R ρ r D C)
    (hA : OuterStem k m Q P ξ δ θ ρ r V R A s B)
    (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-Polynomial.C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i)) (hm' : 0 < m)
    (hδ : IsShortestRay k Q ξ δ) (ht : initialDirection ξ δ = phase θ)
    (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 v))
    (hl : SignedLimit k m P ξ l u G δ γ a v) :
    ∀ᶠ i in l, Complex.exp (rootBranch k m P ξ θ a A D C (u i)) =
      terminalCoefficient (G i) := by
  have hγ := innerRay_limit hk hm hQ.ne_zero hM h hp hb hg hl.2.1
  have hv' : phase (θ-a) = v := by
    rw [phase_sub,← ht,hl.2.2.2.1,mul_div_cancel_right₀ _ (phase_ne _)]
  have h₁ := hA.passage hk hm hd hQ hM h hp hb hg hm' hl.2.1 hδ hl.1 ht
    hx.outer_pos hx.inner_gt hx.domain
  have h₂ := match_log (θ := θ) (a := a) (r := r) hb (by rwa [hv']) hl.2.1 hγ hk hm hm'
    hl.2.2.2.2.1

  have h₃ : ∀ᶠ M : ℝ in atTop, ∀ᶠ i in l,
      OverlapAt k m P ξ θ r V R A (u i) (rayLog (θ-a) (u i)) (G i) M := by
    filter_upwards [h₁,h₂] with M hM₁ hM₂
    exact hM₁.and hM₂
  obtain ⟨N,hN⟩ := eventually_atTop.mp h₃
  obtain ⟨M,hM',hN'⟩ := ((eventually_gt_atTop (0:ℝ)).and (eventually_ge_atTop N)).exists
  obtain ⟨K,hK,hk'⟩ := (hx.overlap.and (inner_window hk hm hd hQ hM h hp hb hg hm' hl (3*M))).exists
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show m ≤ k+1 by omega)
  have hpow := (hδ.departure_pow hk hm hd hQ hM h hp hn.symm).1
  rw [ht] at hpow
  filter_upwards [hg,hN M hN',hN (2*M) (by linarith),
    (tendsto_nhds_of_tendsto_nhdsWithin hb).eventually hK,hk',
    hb.eventually self_mem_nhdsWithin] with i hi hi₁ hi₂ hi₃ hi₄ hi₅
  exact matched_action hi hk hd hQ hM hn.symm hp h hpow
    (exp_rayLog (θ-a) hi₅) hi₃ hM' hi₄ hi₁ hi₂

end HeunSpectralTrees.Geometry
