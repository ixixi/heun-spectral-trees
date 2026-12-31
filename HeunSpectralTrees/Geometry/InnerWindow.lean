module

public import HeunSpectralTrees.Geometry.ScaledDirection
public import HeunSpectralTrees.Geometry.SlitLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The full rescaled initial interval stays in a single slit patch -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


theorem inner_open_window [l.NeBot] (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hm' : 0 < m) {a : ℝ} {v : ℂ} (hl : SignedLimit k m P ξ l u G δ γ a v)
    {M : ℝ} :
    ∀ᶠ i in l, ∀ s ∈ Ioc 0 M, innerRay k m P ξ (u i) (G i) s ∈ innerSlit := by
  have hγ := hl.2.1
  have hc := innerRay_limit hk hm hQ.ne_zero hM h hp hb hg hγ
  let W := fun i => innerRay k m P ξ (u i) (G i)
  have hx : ∀ᶠ p in l ×ˢ 𝓝ˢ (Icc (0:ℝ) M), 0 < p.2 → W p.1 p.2 ∈ innerSlit := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro t ht
    rcases ht.1.eq_or_lt with he|ht'
    · subst t
      let L := l ×ˢ 𝓝[>] (0:ℝ)
      have hi : Tendsto Prod.fst L l := tendsto_fst
      have hs : Tendsto Prod.snd L (𝓝[>] (0:ℝ)) := tendsto_snd
      have h₁ := inner_start_joint hk hm hd hQ hM h hp (hb.comp hi) (hi.eventually hg)
        (hγ.comp hi) (hl.2.2.2.2.2.2.comp hi) hs
      have h₂ := h₁.eventually
        (Complex.isOpen_slitPlane.mem_nhds (inner_start_slit hk hm hm' hl.2.2.1))
      obtain ⟨A,hA,B,hB,h₃⟩ := eventually_prod_iff.mp h₂
      exact eventually_prod_iff.mpr ⟨A,hA,_,eventually_nhdsWithin_iff.mp hB,
        fun {_} hi {_} hs ht => slit_of_unit (h₃ hi (hs ht))⟩
    · have hi : Tendsto Prod.fst (l ×ˢ 𝓝 t) l := tendsto_fst
      have hs : Tendsto Prod.snd (l ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
      have he := innerRay_eval hk hm hQ.ne_zero hM h hp (hb.comp hi) (hi.eventually hg)
        (hγ.comp hi) hs
      exact (he.eventually (open_innerSlit.mem_nhds (inner_slit hk hm hm' hc t ht').2)).mono
        fun _ h _ => h
  filter_upwards [hx.curry] with i hi s hs
  exact hi.self_of_nhdsSet s (Ioc_subset_Icc_self hs) hs.1

theorem inner_window [l.NeBot] (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hm' : 0 < m) {a : ℝ} {v : ℂ} (hl : SignedLimit k m P ξ l u G δ γ a v)
    (M : ℝ) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ i in l, ∀ s ∈ Ioc 0 M,
      innerRay k m P ξ (u i) (G i) s ∈ innerPatch K := by
  have hγ := hl.2.1
  have hc := innerRay_limit hk hm hQ.ne_zero hM h hp hb hg hγ
  obtain ⟨R,hR⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := M)).image hc.2.1).isBounded.subset_ball (0:ℂ)
  filter_upwards [eventually_ge_atTop R] with K hK
  let W := fun i => innerRay k m P ξ (u i) (G i)
  have hx : ∀ᶠ p in l ×ˢ 𝓝ˢ (Icc (0:ℝ) M), W p.1 p.2 ∈ ball (0:ℂ) K := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro t ht
    have hi : Tendsto Prod.fst (l ×ˢ 𝓝 t) l := tendsto_fst
    have hs : Tendsto Prod.snd (l ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
    have he := innerRay_eval hk hm hQ.ne_zero hM h hp (hb.comp hi) (hi.eventually hg)
      (hγ.comp hi) hs
    exact he.eventually (isOpen_ball.mem_nhds (ball_subset_ball hK (hR (mem_image_of_mem γ ht))))
  filter_upwards [hx.curry,inner_open_window hk hm hd hQ hM h hp hb hg hm' hl (M := M)]
    with i hi hi' s hs
  exact ⟨hi' s hs,hi.self_of_nhdsSet s (Ioc_subset_Icc_self hs)⟩

end HeunSpectralTrees.Geometry
