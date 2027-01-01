module

public import HeunSpectralTrees.WidthClosure.Open
public import HeunSpectralTrees.LowRadial.FanMotion

@[expose] public section

/-! # A labelled shortest seam stays continuous when the root labels are forgotten -/

namespace HeunSpectralTrees.LowRadial
open Set Metric Filter Topology Geometry Selection WidthClosure LowContact.Motion
noncomputable section

variable {k : ℕ} {X : ℕ → Fin (k+1) → ℂ} {Y : Fin (k+1) → ℂ}
    {G : ℕ → ℝ → ℂ} {γ : ℝ → ℂ} {u : ℕ → ℝ} {s : ℝ} {K : Set ℂ}

theorem seam_closed (hk : 2 ≤ k) (hY : Tendsto X atTop (𝓝 Y))
    (hm : ∀ z, (rootPolynomial Y).rootMultiplicity z < k)
    (hγ : RayAt (Y,(0:ℂ)) γ) (hr : ∀ n, RayAt (X n,(0:ℂ)) (G n))
    (hb : Tendsto (fun n => terminalCoefficient (G n)) atTop (𝓝 (terminalCoefficient γ)))
    (hu : Tendsto u atTop (𝓝 s)) (hK : IsClosed K) (h : ∀ n, G n (u n) ∈ K) :
    γ s ∈ K := by
  have hk' : 0 < k := by omega
  let p := (Y,(0:ℂ))
  let Z (n : ℕ) := (X n,(0:ℂ))
  let f (n : ℕ) := (Z n,G n)
  have hz : Tendsto Z atTop (𝓝 p) := hY.prodMk_nhds tendsto_const_nhds
  obtain ⟨δ,hδ,hc⟩ := compact_labelled_rays hk' hm 0
  obtain ⟨⟨q,η⟩,⟨_,hη⟩,ht⟩ := hc.exists_mapClusterPt_of_frequently (f := f)
    ((hz.eventually (closedBall_mem_nhds p hδ)).mono fun n hn => ⟨hn,hr n⟩).frequently
  obtain ⟨U,hU,hf⟩ := mapClusterPt_iff_ultrafilter.mp ht
  have hq : q = p := tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hf)
    (hz.mono_left hU)
  subst q
  have hg : Tendsto G (U : Filter ℕ) (𝓝 η) := continuous_snd.continuousAt.tendsto.comp hf
  have he := tendsto_nhds_unique (moving_terminal (p := p) hη hk' hm
    (hz.mono_left hU) hg (Eventually.of_forall hr)) (hb.mono_left hU)
  have he' := hγ.eq_of_terminal hη hk' (natDegree_rootPolynomial Y)
    (monic_rootPolynomial Y) hm (congrArg unitDirection he.symm)
  rw [he']
  exact hK.mem_of_tendsto (moving_ray_eval hk' hm (hY.mono_left hU)
    (tendsto_const_nhds (x := (0:ℂ))) hg (Eventually.of_forall hr) (hu.mono_left hU))
    (Eventually.of_forall h)

end
end HeunSpectralTrees.LowRadial
