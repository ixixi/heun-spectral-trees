module

public import HeunSpectralTrees.Selection.GlueWedgeSlice

/-!
# The full strict sublevel near the initial vertex
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open scoped Real

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a : ℂ} {r : ℝ}
    {Γ : Bool → ℝ → ℂ} {B K : ℂ → ℂ}

theorem AdjacentPair.lower_apex (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B K) (hr : 0 < r)
    (hlev : closedRadius k a (pairSector Γ) K t ≤ r) :
    OneLowerSide (lowerLevel (pairSector Γ) (closedRadius k a (pairSector Γ) K) r) t := by
  obtain ⟨F,G,ha⟩ := apex_chart h.pos h.mark
  obtain ⟨D,hD⟩ := h.apex_lines ha
  let T := wedgeTip k (seamWidth Γ)
  let V := initialWedge k ∩ ball T r
  let U := lowerLevel (pairSector Γ) (closedRadius k a (pairSector Γ) K) r
  let W := fun z ↦ wedgeUnroll k D (F z)
  let g := wedgeInverse k G D
  have hsub : U ⊆ pairSector Γ := fun _ hz ↦ hz.1
  have hlog : Tendsto Complex.log (𝓝[V] 0) leftEnd := log_leftEnd inter_subset_left
  have hg : Tendsto g leftEnd (𝓝 t) := by
    have he := ha.local_right.self_of_nhds.1.continuousAt.tendsto.comp
      (wedgeParameter_limit h.pos D)
    rwa [ha.inverse_base] at he
  obtain ⟨ht,he⟩ := hD.apex_cover h ha hd
  have hw := ht.mono_left (nhdsWithin_mono t hsub)
  have hmodel := hD.radius_model h ha hd
  have h₀ : ‖(0:ℂ)-T‖ ≤ r :=
    (extendFrom_eq h.mark_closure (h.radius_apex hd)).symm.trans_le hlev
  refine OneLowerSide.of_chart ((initialWedge_convex k).inter (convex_ball T r))
    (wedge_slice h.order h.width.1.1 hr h₀) (hg.comp hlog) (exp_leftEnd.comp hw) ?_ ?_

  · filter_upwards [he.filter_mono (nhdsWithin_mono t hsub),hw.eventually hmodel,
      self_mem_nhdsWithin] with z hz hz' hu
    have heq := Complex.log_exp ((neg_neg_of_pos Real.pi_pos).trans hz.2.1)
      (hz.2.2.le.trans (flatGap_le_pi h.order))
    refine ⟨by dsimp only [Function.comp_apply]; rw [heq]; exact hz.1,
      initialWedge_exp h.order hz.2,?_⟩
    have hr' := hu.2
    rw [hd.radius_inner h.pos hu.1] at hr'
    rw [mem_ball,dist_eq_norm,Function.comp_apply,show T = _ from (rfl : T = wedgeTip k (seamWidth Γ)),← (hz' hz.2).2.2,hz.1]
    exact hr'
  · filter_upwards [hlog.eventually hmodel,self_mem_nhdsWithin] with w hw hw'
    obtain ⟨hu,hg',heq⟩ := hw (initialWedge_log h.order hw'.1)
    have him : 0 < w.im := hw'.1.1
    have hn : w ≠ 0 := fun he ↦ him.ne' (congrArg Complex.im he)
    rw [Complex.exp_log hn] at heq
    refine ⟨⟨hu,?_⟩,(hg'.continuousAt.comp
      (continuousAt_clog (Or.inr him.ne'))).continuousWithinAt⟩
    dsimp only [Function.comp_apply]
    rw [hd.radius_inner h.pos hu,heq,← dist_eq_norm]
    exact hw'.2

end HeunSpectralTrees.Selection
