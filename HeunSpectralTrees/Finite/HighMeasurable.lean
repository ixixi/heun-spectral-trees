module

public import HeunSpectralTrees.Finite.HighIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-! # Measurability and absolute integrability of the corrected cost -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory

noncomputable section

variable {k : ℕ} {s : ℝ → Profile k}

namespace Dynamics

variable (h : Dynamics s)

include h

theorem measurable_p : Measurable (fun t => (s t).p) :=
  (continuous_iff_continuousAt.mpr fun t => (h.dp t).continuousAt).measurable

theorem measurable_H : Measurable (fun t => (s t).H) :=
  (continuous_iff_continuousAt.mpr fun t => (h.dH t).continuousAt).measurable

theorem measurable_R : Measurable (fun t => (s t).R) :=
  (continuous_iff_continuousAt.mpr fun t => (h.dR t).continuousAt).measurable

theorem measurable_G : Measurable (fun t => (s t).G) :=
  (continuous_iff_continuousAt.mpr fun t => (h.dG t).continuousAt).measurable

theorem measurable_F : Measurable (fun t => (s t).F) := by
  have he : (fun t => (s t).F) = (fun t => -deriv (fun x => (s x).G) t) := by
    funext t
    rw [(h.dG t).deriv,neg_neg]
  rw [he]
  exact (measurable_deriv _).neg

theorem measurable_u : Measurable (fun t => (s t).u) := by
  have he : (fun t => (s t).u) = (fun t => (s t).F/(s t).R) := by
    funext t
    rw [Profile.F,mul_div_cancel_left₀ _ (s t).hR.ne']
  rw [he]
  exact h.measurable_F.div h.measurable_R

theorem measurable_cost (r : Fin 6) (hr : (constants r).HasOrder k) :
    Measurable (fun t => ((s t).datum r hr).cost) := by
  let f := fun t => (s t).datum r hr
  have hp : Measurable (fun t => (f t).p) := h.measurable_p
  have hD : Measurable (fun t => (f t).D) := h.measurable_H.add
    (h.measurable_R.mul measurable_const)
  have hz : Measurable (fun t => (f t).z) := h.measurable_G.div h.measurable_R
  have hv : Measurable (fun t => (f t).v) := h.measurable_F.div h.measurable_G
  have hu : Measurable (fun t => (f t).u) := hz.mul hv
  have hb : Measurable (fun t => (f t).b) := hp.mul (measurable_const.sub hu)
  have hρ : Measurable (fun t => (f t).ρ) := (measurable_const.sub hp).add (hp.mul hz)
  have ht : Measurable (fun t => (f t).t) := hρ.add (hp.mul (show Measurable (fun _ : ℝ => invN k) from measurable_const))
  have hR : Measurable (fun t => (f t).R) := (hD.mul hp).div ht
  have hG : Measurable (fun t => (f t).G) := hR.mul hz
  have hF : Measurable (fun t => (f t).F) := hG.mul hv
  have hd : Measurable (fun t => (f t).d) :=
    show Measurable (fun _ : ℝ => ((constants r).d : ℝ)/1000) from measurable_const
  have hY : Measurable (fun t => (f t).Y) := by unfold Datum.Y denom; fun_prop
  have hW : Measurable (fun t => (f t).W) := by unfold Datum.W; fun_prop
  have hV : Measurable (fun t => (f t).V) := by
    change Measurable (fun t => min (1450/1000 : ℝ) (max 1 (2*Real.pi/((k:ℝ)*(f t).p))))
    fun_prop
  have hU : Measurable (fun t => (f t).U) := by
    change Measurable (fun t => if (f t).p ≤ 1050/1000 ∧ (constants r).U = 837
      then (823:ℝ)/1000 else ((constants r).U:ℝ)/1000)
    exact Measurable.ite ((measurableSet_le hp measurable_const).inter (MeasurableSet.const _))
      measurable_const measurable_const
  have hL : Measurable (fun t => (f t).L) := by unfold Datum.L; fun_prop
  have hM : Measurable (fun t => (f t).M) := by unfold Datum.M; fun_prop
  have hL' : Measurable (fun t => (f t).Lstar) := by unfold Datum.Lstar; fun_prop
  have hq : Measurable (fun t => (f t).r2) := by unfold Datum.r2 r₂ quad denom; fun_prop
  change Measurable (fun t => (f t).cost)
  unfold Datum.cost r₀ r₁ mixed quad
  fun_prop

theorem measurable_energyCost (r : Fin 6) (hr : (constants r).HasOrder k) (a : ℝ) :
    Measurable (energyCost s r hr a) := by
  have hF := h.measurable_F
  have hC := h.measurable_cost r hr
  have hp := h.measurable_p
  have hu := h.measurable_u
  unfold energyCost
  fun_prop

end Dynamics

theorem energyCost_integrable (h : Dynamics s) (e : Ends s) {r : Fin 6}
    (hr : (constants r).HasOrder k) (hv : Verified r (constants r).initial)
    {a : ℝ} (ha : aLo ≤ a) :
    Integrable (energyCost s r hr a) :=
  (energyCost_bound h e hr hv ha).2 (h.measurable_energyCost r hr a).aestronglyMeasurable

end
end HeunSpectralTrees.Finite.High
