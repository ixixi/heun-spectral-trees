module

public import HeunSpectralTrees.Periods.RelativeCycle
import Mathlib.Tactic.Ring

/-! # Holomorphy of a relative period from its lifted arc data alone -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t w y u : ℂ} {G F C A : ℂ → ℂ} {R : ℝ}

theorem TipCut.germ (h : TipCut k t w y C R F G) (hf : TipPatch k Q t R F) (hk : 2 ≤ k) :
    AnalyticAt ℂ (tipAction k w G F) t ∧ AnalyticAt ℂ (tipC k w G F) t ∧
      ∀ᶠ s in 𝓝 t, HasDerivAt (tipAction k w G F) (-tipC k w G F s) s := by
  have hk' : 0 < k := by omega
  have hg : AnalyticAt ℂ G t :=
    AnalyticAt.congr (f := fun s => G t * (1-(s-t)*(w-t)⁻¹)^((k:ℂ)⁻¹))
      (analyticAt_const.mul ((analyticAt_const.sub
        ((analyticAt_id.sub analyticAt_const).mul analyticAt_const)).cpow analyticAt_const
          (by simp [one_mem_slitPlane]))) (EventuallyEq.symm (h.shift hf hk'))
  have hg' : ∀ᶠ s in 𝓝 t, w-s ≠ 0 ∧ HasDerivAt G (-(k:ℂ)⁻¹*G s/(w-s)) s := by
    filter_upwards [hg.eventually_analyticAt,h.power.eventually_nhds,
      continuousAt_id.eventually_ne h.ordinary.symm] with s hs hp hn
    have hn' := sub_ne_zero.mpr (show s ≠ w from hn).symm
    refine ⟨hn',cover_parameter_derivative (Q := 1) hk hn' hs.differentiableAt ?_⟩
    filter_upwards [hp] with a ha
    rw [eval_one,one_mul,ha]
  obtain ⟨r,hr,hru⟩ := nhds_basis_closedBall.mem_iff.mp (hg'.and (closedBall_mem_nhds t hf.pos))
  have hd : ∀ᶠ s in 𝓝 t, HasDerivAt (tipAction k w G F) (-tipC k w G F s) s := by
    filter_upwards [ball_mem_nhds t hr] with s hs
    exact tip_derivative hk' (fun _ h => (hru h).1.1) (fun _ h => (hru h).1.2)
      (fun a ha x hx => (hf.factor _ ((convex_closedBall t R).segment_subset
        (hru ha).2 (ball_subset_closedBall h.inside) (tip_segment k w a hx))).1) hs
  have ha : AnalyticAt ℂ (tipAction k w G F) t :=
    analyticAt_iff_eventually_differentiableAt.mpr (hd.mono fun _ h => h.differentiableAt)
  exact ⟨ha,ha.deriv.neg.congr (hd.mono fun s h => by simp [h.deriv]),hd⟩

end HeunSpectralTrees.Periods
