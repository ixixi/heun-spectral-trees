module
public import HeunSpectralTrees.LowRadial.Strip
import Mathlib.Tactic.Linarith

/-! # A compact sublevel set between the two boundary lines -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology Metric InnerProductSpace

variable {a b : ℝ} {f : ℂ → ℝ}

theorem sublevel_closed (hf : HarmonicOnNhd f (strip a b))
    (hb : ∀ p, edge a b p → above a b f p) :
    IsClosed {z ∈ strip a b | f z ≤ 0} := by
  let S := {z ∈ strip a b | f z ≤ 0}
  apply isClosed_of_closure_subset
  intro p hp
  have : (𝓝[S] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hs : S ⊆ strip a b := fun _ h => h.1
  have h : p ∈ strip a b := by
    by_contra hn
    obtain ⟨c,hc,hc'⟩ := hb p (edge_left (closure_mono hs hp) hn)
    obtain ⟨z,hz,hz'⟩ := ((show ∀ᶠ z in 𝓝[S] p, z ∈ S from self_mem_nhdsWithin).and (hc'.filter_mono (nhdsWithin_mono p hs))).exists
    exact hc.not_ge (hz'.trans hz.2)
  exact ⟨h,le_of_tendsto ((hf p h).1.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := S))) ((show ∀ᶠ z in 𝓝[S] p, z ∈ S from self_mem_nhdsWithin).mono fun _ hz => hz.2)⟩

theorem strip_min (hf : HarmonicOnNhd f (strip a b))
    (hb : ∀ p, edge a b p → above a b f p)
    (hr : ∃ R : ℝ, ∀ z ∈ strip a b, R ≤ ‖z‖ → 0 < f z) :
    ∀ z ∈ strip a b, 0 ≤ f z := by
  obtain ⟨R,hR⟩ := hr
  let S := {z ∈ strip a b | f z ≤ 0}
  have hc : IsCompact S := by
    refine (isCompact_closedBall 0 R).of_isClosed_subset (sublevel_closed hf hb) ?_
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact (not_le.mp fun h => (hR z hz.1 h).not_ge hz.2).le
  intro z hz
  by_contra! hn
  have hs : S ⊆ strip a b := fun _ h => h.1
  obtain ⟨p,hp,hp'⟩ := hc.exists_isMinOn ⟨z,hz,hn.le⟩ (hf.continuousOn.mono hs)
  have h₀ : f p < 0 := (hp' (show z ∈ S from ⟨hz,hn.le⟩)).trans_lt hn
  have h₁ : S ∈ 𝓝 p := by
    filter_upwards [(strip_open _ _).mem_nhds hp.1,
      (hf p hp.1).1.continuousAt.eventually (gt_mem_nhds h₀)] with y hy hy'
    exact ⟨hy,hy'.le⟩
  let y : ℂ := ⟨R,p.im⟩
  have hy : y ∈ strip a b := hp.1
  have h₂ : R ≤ ‖y‖ := (le_abs_self y.re).trans (abs_re_le_norm y)
  exact (hR y hy h₂).not_ge ((min_constant hf hp.1 (hp'.isLocalMin h₁) y hy).le.trans hp.2)

end HeunSpectralTrees.LowRadial
