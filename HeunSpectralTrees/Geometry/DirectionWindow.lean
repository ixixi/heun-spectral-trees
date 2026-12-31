module

public import HeunSpectralTrees.Geometry.InnerUnique
public import HeunSpectralTrees.Geometry.InnerGeodesic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform initial window in the rescaled metric -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


theorem innerRay_window [l.NeBot] (hk : 0 < k) (hm : m < k)
    (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hγ : Tendsto (fun i => innerRay k m P ξ (u i) (G i)) l (𝓝 γ))
    {F : ℂ × ℂ → Prop} (hF : ∀ᶠ q in 𝓝 ((0:ℂ),(1:ℂ)), F q) :
    ∃ τ > (0:ℝ), ∀ᶠ i in l, ∀ s ∈ Ioo 0 τ, F (u i,innerRay k m P ξ (u i) (G i) s) := by
  have hγ' := innerRay_limit hk hm hQ.ne_zero hM h hp hb hg hγ
  let L := l ×ˢ 𝓝[>] (0:ℝ)
  have hi : Tendsto Prod.fst L l := tendsto_fst
  have hs : Tendsto Prod.snd L (𝓝 (0:ℝ)) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have he := innerRay_eval hk hm hQ.ne_zero hM h hp (hb.comp hi) (hi.eventually hg)
    (hγ.comp hi) hs
  rw [hγ'.1 0 le_rfl] at he
  have hu := (tendsto_nhds_of_tendsto_nhdsWithin hb).comp hi
  obtain ⟨A,hA,B,hB,h₁⟩ := eventually_prod_iff.mp ((hu.prodMk_nhds he).eventually hF)
  obtain ⟨τ,hτ,h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hB
  refine ⟨τ,hτ,?_⟩
  exact hA.mono fun _ hi _ hs => h₁ hi (h₂ hs)

theorem unitDirection_nonzero {a : ℂ} (ha : a ≠ 0) : unitDirection a ≠ 0 :=
  div_ne_zero ha (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))

theorem innerRay_direction {b D : ℂ} (hp : P.eval ξ ≠ 0) (hb : b ≠ 0)
    (hdir : Tendsto (fun s => unitDirection (γ s-(ξ+b))) (𝓝[>] 0) (𝓝 D)) :
    Tendsto (fun s => unitDirection (innerRay k m P ξ b γ s-1))
      (𝓝[>] 0) (𝓝 (D/unitDirection b)) := by
  have hr := collisionScale_pos k m hp hb
  have hs : Tendsto (fun s => collisionScale k m P ξ b*s) (𝓝[>] 0) (𝓝[>] 0) := by
    have ht := (tendsto_id (x := 𝓝[>] (0:ℝ))).mono_right nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using ht.const_mul (collisionScale k m P ξ b)
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hr hs
  apply ((hdir.comp hs).div_const (unitDirection b)).congr'
  filter_upwards with s
  rw [Function.comp_apply,innerRay,← unitDirection_quotient,← sub_sub,sub_div,div_self hb]

end HeunSpectralTrees.Geometry
