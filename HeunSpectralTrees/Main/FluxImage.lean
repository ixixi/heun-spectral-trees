module

public import HeunSpectralTrees.Main.FluxPush
public import HeunSpectralTrees.Main.FluxCoordinate

/-! # Pullback of a transverse jump to an oriented analytic parameter -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Periods Complex Filter Set Transfer Selection Polynomial MeasureTheory Metric
open scoped Topology Real
variable {k : ℕ} {Q : ℂ[X]} {z : ℝ → ℂ} {u : ℝ} {A B : ℂ → ℂ}
    {γ δ : ℝ → ℂ} {r : ℝ} {w : ℂ → ℂ}

theorem recover_on_curve (hb : TwoBranches k Q (z u) γ δ A B)
    (hz : AnalyticAt ℝ z u) (hr : 0 < r) (h₀ : w 0 = z u)
    (hw : AnalyticOnNhd ℂ w (ball 0 r)) (hi : LeftInvOn (actionChart A B (z u)) w (ball 0 r))
    (he : ∀ᶠ x in 𝓝 u, (actionChart A B (z u) (z x)).re = 0) :
    ∀ᶠ x in 𝓝 u, edgeCurve w (arcParameter A B (z u) z x) = z x := by
  obtain ⟨g,_,_,_,hg⟩ := regular_action_chart hb.left hb.right hb.different
  let f := actionChart A B (z u)
  have hf : ContinuousAt f (z u) := ((hb.left.sub hb.right).sub analyticAt_const).continuousAt
  have ht : Tendsto (f ∘ z) (𝓝 u) (𝓝 0) := by
    simpa [f,actionChart] using hf.tendsto.comp hz.continuousAt.tendsto
  have hwt : Tendsto w (𝓝 0) (𝓝 (z u)) := h₀ ▸ (hw _ (mem_ball_self hr)).continuousAt.tendsto
  filter_upwards [he,(hwt.comp ht).eventually hg,hz.continuousAt.eventually hg,
    ht.eventually (ball_mem_nhds _ hr)] with x hx hx' hzx hv
  have hv' : f (z x) ∈ ball (0:ℂ) r := hv
  have hq : g (actionChart A B (z u) (w (f (z x)))) = w (f (z x)) := hx'
  rw [hi hv',hzx] at hq
  rw [edgeCurve,arcParameter]
  have ha : ((f (z x)).im:ℂ)*I = f (z x) := by
    simpa [f,hx] using re_add_im (f (z x))
  exact (congrArg w ha).trans hq.symm

theorem edgeCurve_injective {t : ℂ}
    (h : LeftInvOn (actionChart A B t) w (ball 0 r)) :
    InjOn (edgeCurve w) (Ioo (-r) r) := by
  intro u hu v hv he
  exact ofReal_injective (mul_right_cancel₀ I_ne_zero
    (h.injOn (imaginary_mem_ball hu) (imaginary_mem_ball hv) he))

end HeunSpectralTrees.Planar
