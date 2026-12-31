module

public import HeunSpectralTrees.WidthClosure.Collision
public import HeunSpectralTrees.Geometry.MovingCompact
public import HeunSpectralTrees.Geometry.MovingTerminal
public import HeunSpectralTrees.Geometry.TipCount
import Mathlib.Topology.Ultrafilter

/-! # Recovery of actual minimizing seams with the limiting terminal coefficients -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Metric

variable {k : ℕ} {X : ℕ → Fin (k+1) → ℂ} {Y : Fin (k+1) → ℂ}
    {G : ℕ → ℝ → ℂ} {b : ℂ}

theorem end_at_limit (hk : 2 ≤ k) (hY : Tendsto X atTop (𝓝 Y))
    (hm : ∀ z, (rootPolynomial Y).rootMultiplicity z < k)
    (hr : ∀ n, RayAt (X n,(0:ℂ)) (G n))
    (hb : Tendsto (fun n => terminalCoefficient (G n)) atTop (𝓝 b)) :
    b ∈ rayEnds Y := by
  have hk' : 0 < k := by omega
  let p := (Y,(0:ℂ))
  let Z (n : ℕ) := (X n,(0:ℂ))
  let f (n : ℕ) := (Z n,G n)
  have hz : Tendsto Z atTop (𝓝 p) := hY.prodMk_nhds tendsto_const_nhds
  obtain ⟨δ,hδ,hc⟩ := compact_labelled_rays hk' hm 0
  obtain ⟨⟨q,γ⟩,⟨_,hγ⟩,ht⟩ := hc.exists_mapClusterPt_of_frequently (f := f)
    ((hz.eventually (closedBall_mem_nhds p hδ)).mono fun n hn => ⟨hn,hr n⟩).frequently
  obtain ⟨U,hU,hf⟩ := mapClusterPt_iff_ultrafilter.mp ht
  have hq : q = p := tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hf)
    (hz.mono_left hU)
  subst q
  have hu : Tendsto G (U : Filter ℕ) (𝓝 γ) := continuous_snd.continuousAt.tendsto.comp hf
  exact ⟨γ,hγ,tendsto_nhds_unique (moving_terminal (p := p) hγ hk' hm
    (hz.mono_left hU) hu (Eventually.of_forall hr)) (hb.mono_left hU)⟩

theorem marked_at_limit (hk : 2 ≤ k) (hX : ∀ n, X n ∈ normalizedTies k)
    (hY : Tendsto X atTop (𝓝 Y))
    (hm : ∀ z, (rootPolynomial Y).rootMultiplicity z < k) : 1 ∈ rayEnds Y := by
  choose G hr he using fun n => (show ∃ γ, RayAt (X n,(0:ℂ)) γ ∧
    terminalCoefficient γ = 1 from (hX n).2.2)
  exact end_at_limit hk hY hm hr (tendsto_const_nhds.congr (fun n => (he n).symm))

end HeunSpectralTrees.WidthClosure
