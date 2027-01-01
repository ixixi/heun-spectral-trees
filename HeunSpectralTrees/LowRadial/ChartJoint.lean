module

public import HeunSpectralTrees.LowRadial.ChartUnique
public import HeunSpectralTrees.LowRadial.ChartCompact
public import HeunSpectralTrees.LowRadial.ChartControl
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.Sequences

@[expose] public section

/-! # Joint continuity on the closed wedge from continuity along the horizontal seam -/

namespace HeunSpectralTrees.LowRadial
open Set Metric Filter Topology Complex LowContact.Hull
noncomputable section

variable {T : ℂ} {F : ℝ → ℂ → ℂ} {C : ℝ} {D : Set ℝ}

theorem chart_joint (h : 0 < T.im)
    (hc : ∀ t ∈ D, ContinuousOn (F t) (closure (chartRegion T)))
    (hf : ∀ t ∈ D, F t 0 = 0)
    (hd : ∀ t ∈ D, ∀ z ∈ chartRegion T, DifferentiableAt ℂ (F t) z)
    (hC : 0 ≤ C)
    (hb : ∀ t ∈ D, ∀ z ∈ chartRegion T, ‖deriv (F t) z‖ ≤ C * (1 + ‖F t z‖))
    (he : ∀ x ∈ Ioo (0:ℝ) 2, ContinuousOn (fun t => F t x) D) :
    ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (D ×ˢ closure (chartRegion T)) := by
  let K := closure (chartRegion T)
  have hball : chartRegion T ⊆ ball (0:ℂ) 2 := inter_subset_right
  have hb' : K ⊆ closedBall 0 2 :=
    closure_minimal (hball.trans ball_subset_closedBall) isClosed_closedBall
  have hk : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hb'
  have h₀ : (0:ℂ) ∈ K := by
    apply isOpen_ball.closure_inter
    have hq := grid_closed h.ne' (le_refl 0) (show (0:ℝ) ∈ Icc 0 1 by simp)
    exact ⟨by simpa [grid] using hq,by simp⟩
  have hs : Convex ℝ (chartRegion T) := (convex_W T).inter (convex_ball _ _)
  have hl (t) (ht : t ∈ D) := chart_control hs hball h₀ (hc t ht) (hf t ht) (hd t ht) hC (hb t ht)
  have hg (t) (ht : t ∈ D) : DifferentiableOn ℂ (F t) (chartRegion T) :=
    fun z hz => (hd _ ht _ hz).differentiableWithinAt
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_isClosed.mpr fun s hs' => IsSeqClosed.isClosed ?_
  intro y p hy hp
  let u := fun n => (y n).val.1
  let v := fun n => (y n).val.2
  have hu : Tendsto u atTop (𝓝[D] p.val.1) := tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hp,
      Eventually.of_forall (fun n => (y n).property.1)⟩
  have hv : Tendsto v atTop (𝓝[K] p.val.2) := tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp hp,
      Eventually.of_forall (fun n => (y n).property.2)⟩
  obtain ⟨g,φ,hφ,ht⟩ := chart_compact (f := fun n => F (u n)) hk hb' h₀
    (fun n => hl _ (y n).property.1) (fun n => hf _ (y n).property.1)
  have hcg : ContinuousOn g K :=
    ht.continuousOn (Eventually.of_forall (fun n => hc _ (y (φ n)).property.1)).frequently
  have hdg : DifferentiableOn ℂ g (chartRegion T) :=
    (ht.mono subset_closure).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall (fun n => hg _ (y (φ n)).property.1)) ((open_W T).inter isOpen_ball)
  have he' : EqOn g (F p.val.1) K := by
    refine chart_unique h hcg (hc _ p.property.1) hdg (hg _ p.property.1) ?_
    intro x hx
    exact tendsto_nhds_unique (ht.tendsto_at (chart_real h hx))
      (((he x hx _ p.property.1).tendsto.comp hu).comp hφ.tendsto_atTop)
  have hq := ht.tendsto_comp (hcg _ p.property.2) (hv.comp hφ.tendsto_atTop)
  rw [he' p.property.2] at hq
  exact hs'.mem_of_tendsto hq (Eventually.of_forall fun n => hy (φ n))

end
end HeunSpectralTrees.LowRadial
