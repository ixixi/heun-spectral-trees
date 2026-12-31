module

public import HeunSpectralTrees.Geometry.MatchDirection
public import HeunSpectralTrees.Geometry.AnnularCoordinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform direction on the entire intermediate passage -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


theorem intermediate_uniform {σ : ι → ℝ} {F : ι → ℝ → ℂ} {a c : ℂ} {f : ℝ → ℂ}
    (hn : 0 < n)
    (hσ : ∀ᶠ i in l, 0 < σ i)
    (hc : ∀ᶠ i in l, ContinuousOn (F i) (Ioi 0))
    (hp : Tendsto (fun p => F p.1 p.2 ^ n) (intermediate l σ) (𝓝 c))
    (hf : ∀ s > (0:ℝ), Tendsto (fun i => F i s) l (𝓝 (f s)))
    (ha : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun p => F p.1 p.2) (intermediate l σ) (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hn' : a ≠ a+(ε:ℂ) :=
    fun h => (Complex.ofReal_ne_zero.mpr he.ne') ((left_eq_add.mp h))
  obtain ⟨r,⟨hr,hr'⟩,hs⟩ := power_separator hn c hn'
  rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he] at hr'
  obtain ⟨N,hN,R,hR,h₁⟩ := intermediate_window hσ (hp.eventually hs)
  obtain ⟨s,⟨hs₀,hsR⟩,h₂⟩ := (Eventually.and (show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioc 0 R from
    Ioc_mem_nhdsGT hR) (Metric.tendsto_nhds.mp ha r hr)).exists
  have h₃ := ((hf s hs₀).dist tendsto_const_nhds).eventually (gt_mem_nhds h₂)
  filter_upwards [intermediate_fst.eventually (hc.and (h₁.and h₃)),
    intermediate_small hσ N,intermediate_snd.eventually (Ioc_mem_nhdsGT hs₀)]
    with ⟨i,x⟩ ⟨hi,h₁',h₃'⟩ h₄ ⟨hx,hxs⟩
  by_contra! hbad
  have h₅ : ContinuousOn (fun t => dist (F i t) a) (Icc x s) :=
    fun t ht => ((hi.mono (show Icc x s ⊆ Ioi 0 from fun _ h => hx.trans_le h.1)) t ht).tendsto.dist
      (tendsto_const_nhds (x := a))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hxs h₅ ⟨h₃'.le,hr'.le.trans hbad⟩
  exact h₁' t ⟨h₄.le.trans ht.1,ht.2.trans hsR⟩ _ rfl he

theorem outer_window [l.NeBot] (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hm' : 0 < m) (hγ : Tendsto (fun i => innerRay k m P ξ (u i) (G i)) l (𝓝 γ))
    (hδ : IsShortestRay k Q ξ δ) (hG : Tendsto G l (𝓝 δ))
    {θ ρ r : ℝ} (ht : initialDirection ξ δ = phase θ) (hρ : 0 < ρ) (hr : 1 < r) :
    ∃ N > (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ i in l,
      ∀ s ∈ Icc (collisionScale k m P ξ (u i)*N) R,
        OuterDomain θ ρ r (u i,G i s-ξ) := by
  let σ := fun i => collisionScale k m P ξ (u i)
  let L := intermediate l σ
  have hσ : ∀ᶠ i in l, 0 < σ i :=
    (hb.eventually self_mem_nhdsWithin).mono fun i hi => collisionScale_pos k m hp hi
  have hn : m + (k+1-m) = k+1 := by omega
  have hpw := intermediate_phase hk hm hd hQ hM h hp hb hg hm' hγ hn
  have hh := hδ.initial_direction hk hd hQ hM
  rw [ht] at hh
  have hc : ∀ᶠ i in l, ContinuousOn (fun s => unitDirection (G i s-ξ)) (Ioi 0) := by
    filter_upwards [hg] with i hi s hs
    apply unitDirection_tendsto ((hi.2.1.continuousAt.continuousWithinAt
      (s := Ioi 0) (x := s)).tendsto.sub_const ξ)
    intro h₁
    apply (hi.regular hk hd hM hs).2
    rw [sub_eq_zero.mp h₁,factor_eval h,sub_self,zero_pow hm'.ne',zero_mul]
  have hv := intermediate_uniform (F := fun i s => unitDirection (G i s-ξ))
    (show 0 < k+1-m by omega) hσ hc hpw (fun s hs =>
      unitDirection_tendsto ((tendsto_pi_nhds.mp hG s).sub_const ξ)
        (sub_ne_zero.mpr (hδ.regular hk hd hM hs).1)) hh
  have hf : Tendsto Prod.fst L l := intermediate_fst
  have hs : Tendsto Prod.snd L (𝓝[>] (0:ℝ)) := intermediate_snd
  have h₁ := collision_near hk hd hQ hM (hb.comp hf) (hf.eventually hg) hs
  have h₂ := collision_far hk hm hd hM h hp (hb.comp hf) (hf.eventually hg) hs intermediate_div
  have hne : ∀ᶠ p in L, G p.1 p.2 - ξ ≠ 0 := by
    filter_upwards [hf.eventually hg,hs.eventually self_mem_nhdsWithin] with p hi hx h₁'
    apply (hi.regular hk hd hM hx).2
    rw [sub_eq_zero.mp h₁',factor_eval h,sub_self,zero_pow hm'.ne',zero_mul]
  have h₃ := rayLog_limit hne hv
  have h₄ := h₂.inv_tendsto_atTop.eventually (gt_mem_nhds (inv_pos.mpr (zero_lt_one.trans hr)))
  apply intermediate_window (F := fun p : ι × ℝ => OuterDomain θ ρ r (u p.1,G p.1 p.2-ξ)) hσ
  filter_upwards [h₃,h₁.eventually (ball_mem_nhds _ hρ),h₄] with p hp' hp'' hp'''
  exact ⟨hp'.2,by simpa [mem_ball,dist_eq_norm] using hp'',by simpa only [Pi.inv_apply,← norm_inv,inv_div,Function.comp_apply] using! hp'''⟩

end HeunSpectralTrees.Geometry
