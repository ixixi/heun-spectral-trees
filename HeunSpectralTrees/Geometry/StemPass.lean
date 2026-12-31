module

public import HeunSpectralTrees.Geometry.OuterStem
public import HeunSpectralTrees.Geometry.IntermediateUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Transport across the annulus to every sufficiently late inner time -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B : ℝ} {V R : AnnularPair → ℂ} {A : ℂ → ℂ}

theorem moving_fixed_eval
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hG : Tendsto G l (𝓝 δ)) (hs : Tendsto S l (𝓝 s)) :
    Tendsto (fun i => G i (S i)) l (𝓝 (δ s)) := by
  obtain ⟨a,ha⟩ := exists_root_labels hd
  have he := rootPolynomial_of_monic hQ ha
  subst Q
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin hb).const_add ξ
  rw [add_zero] at ht
  exact moving_ray_eval hk hM tendsto_const_nhds ht hG hg hs

theorem OuterStem.passage [l.NeBot] (hA : OuterStem k m Q P ξ δ θ ρ r V R A s B)
    (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i)) (hm' : 0 < m)
    (hγ : Tendsto (fun i => innerRay k m P ξ (u i) (G i)) l (𝓝 γ))
    (hδ : IsShortestRay k Q ξ δ) (hG : Tendsto G l (𝓝 δ))
    (ht : initialDirection ξ δ = phase θ) (hρ : 0 < ρ) (hr : 1 < r)
    (ha : AnnularDomain k m (collisionUnit k P ξ) V R ρ r) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ i in l,
      let t := collisionScale k m P ξ (u i)*M
      Complex.exp (A (u i) + outerLift k m P ξ θ V R (u i) (G i t) - (t:ℂ)) =
        terminalCoefficient (G i) := by
  obtain ⟨N,hN,R₀,hR₀,hwin'⟩ := outer_window hk hm hd hQ hM h hp hb hg hm' hγ hδ hG ht hρ hr
  have hu' : ∀ᶠ p in l ×ˢ 𝓝ˢ (Icc R₀ B), OuterDomain θ ρ r (u p.1,G p.1 p.2-ξ) := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro t ht
    have hi : Tendsto Prod.fst (l ×ˢ 𝓝 t) l := tendsto_fst
    have hs : Tendsto Prod.snd (l ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
    have he := moving_fixed_eval hk hd hQ hM (hb.comp hi) (hi.eventually hg) (hG.comp hi) hs
    have hu := tendsto_nhds_of_tendsto_nhdsWithin (hb.comp hi)
    exact (hu.prodMk_nhds (he.sub_const ξ)).eventually
      (hA.window t ⟨hR₀.trans_le ht.1,ht.2⟩).open_nhds
  have hwin : ∀ᶠ i in l, ∀ x ∈ Icc (collisionScale k m P ξ (u i)*N) B,
      OuterDomain θ ρ r (u i,G i x-ξ) := by
    filter_upwards [hu'.curry,hwin'] with i hi h' x hx
    rcases le_total x R₀ with h'₁|h'₁
    · exact h' x ⟨hx.1,h'₁⟩
    · exact hi.self_of_nhdsSet x ⟨h'₁,hx.2⟩
  have hs := hA.time
  have ho := hA.window s ⟨hs.1,hs.2.le⟩
  have hvel := hA.velocity
  have hend := hA.terminal

  have hb' := tendsto_nhds_of_tendsto_nhdsWithin hb
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show m ≤ k+1 by omega)
  have hpow := (hδ.departure_pow hk hm hd hQ hM h hp hn.symm).1
  rw [ht] at hpow
  let U := outerCoordinate k m P ξ θ V R
  have hder : Tendsto (fun i => fiberRate U (u i,G i s-ξ) * deriv (G i) s) l (𝓝 1) := by
    have hu' : ContinuousAt (fiberRate U) (0,δ s-ξ) :=
      (vertical_analytic (outerCoordinate_regular ha ho).1).continuousAt
    have hvel' : fiberRate U (0,δ s-ξ) * deriv δ s = 1 := by
      unfold U
      rw [(outerCoordinate_regular ha ho).2,hvel]
    rw [← hvel']
    exact (hu'.tendsto.comp (hb'.prodMk_nhds ((tendsto_pi_nhds.mp hG s).sub_const ξ))).mul
      (moving_fixed_velocity hδ hk hd hQ hM hs.1 hb hg hG)
  have hσ := (collisionScale_zero hk hm P ξ).comp hb'
  filter_upwards [eventually_gt_atTop N] with M hM'
  have h₁ := hσ.mul_const M
  rw [zero_mul] at h₁
  filter_upwards [hg,hwin,(hb'.prodMk_nhds hG).eventually hend, hb.eventually self_mem_nhdsWithin,
    h₁.eventually (gt_mem_nhds hs.1),eventually_one_power hk (w := 1) hder]
    with i hi hw he hn' hlt hel
  let σ := collisionScale k m P ξ (u i)
  let F := outerLift k m P ξ θ V R (u i)
  have hσ' := collisionScale_pos k m hp hn'
  have h₁' : σ*N < σ*M := mul_lt_mul_of_pos_left hM' hσ'
  have hs' : s ∈ Ioo (σ*N) B := ⟨h₁'.trans hlt,hs.2⟩
  have ht' : σ*M ∈ Ioo (σ*N) B := ⟨h₁',lt_trans hlt hs.2⟩
  have hv (x) (hx : x ∈ Ioo (σ*N) B) :=
    outerLift_regular hk hn.symm hp h hpow ha (hw x (Ioo_subset_Icc_self hx))
  have h₂ : deriv F (G i s) * deriv (G i) s = 1 := by
    unfold F
    rw [(hv s hs').2.1]
    apply hel
    unfold U
    rw [← (hv s hs').2.1,mul_pow,(hv s hs').2.2]
    exact hi.phase_eq_one hk hd hQ hM hs.1
  have h₃ := (hi.flat_affine (U := F) hk hd hQ hM isOpen_Ioo isPreconnected_Ioo
    (fun x hx => ⟨(mul_pos hσ' hN).trans hx.1,(hv x hx).1,(hv x hx).2.2⟩) hs' ht').2
  rw [h₂,mul_one,Complex.ofReal_sub] at h₃
  rw [← he hi]
  congr 1
  change _ + F (G i (σ*M)) - ((σ*M:ℝ):ℂ) = _ + F (G i s) - (s:ℂ)
  linear_combination h₃

end HeunSpectralTrees.Geometry
