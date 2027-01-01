module

public import HeunSpectralTrees.Finite.HighMeasurable
public import HeunSpectralTrees.Finite.HighTangent

@[expose] public section

/-! # From the tangent and the pointwise bound to the final scalar error -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory

noncomputable section

variable {k : ℕ} {s : ℝ → Profile k} {r : Fin 6}

def logDensity (s : ℝ → Profile k) (t : ℝ) :=
  (s t).p^2*(s t).u^2*(1-(s t).u)^2

def costDensity (s : ℝ → Profile k) (r : Fin 6) (hr : (constants r).HasOrder k) (t : ℝ) :=
  (s t).F*((s t).datum r hr).cost

theorem logDensity_nonneg (s : ℝ → Profile k) (t : ℝ) : 0 ≤ logDensity s t :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem Dynamics.logDensity_measurable (h : Dynamics s) : Measurable (logDensity s) := by
  have hp := h.measurable_p
  have hu := h.measurable_u
  unfold logDensity
  fun_prop

theorem logDensity_integral (h : Dynamics s) (e : Ends s) :
    Integrable (logDensity s) ∧ (∫ t, logDensity s t) ≤ 4/27*P k := by
  have hneg : ∀ t, HasDerivAt (fun x => -(4/27)*(s x).p) (4/27*((s t).p^2*(s t).u)) t := by
    intro t
    have dp := h.dp t
    rw [(s t).pb_eq] at dp
    convert dp.const_mul (-(4/27)) using 1
    ring
  have hpt : ∀ t, logDensity s t ≤ 4/27*((s t).p^2*(s t).u) := by
    intro t
    have hu : (s t).u ≤ 1 := by
      rw [Profile.u,div_le_one (s t).hp]
      exact sub_le_self _ (s t).hb.le
    unfold logDensity
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg (s t).p) (s t).hu.le)
      (loss_nonneg _ hu)]
  have hInt := integral_bound_of_primitive hneg (logDensity_nonneg s) hpt
    (e.pBot.const_mul (-(4/27))) (e.pTop.const_mul (-(4/27)))
  exact ⟨hInt.2 h.logDensity_measurable.aestronglyMeasurable,by simpa using hInt.1⟩

theorem cost_and_log (h : Dynamics s) (e : Ends s) (hr : (constants r).HasOrder k)
    (hv : Verified r (constants r).initial) :
    Integrable (costDensity s r hr) ∧
    (∫ t, costDensity s r hr t)+a₀*(∫ t, logDensity s t) ≤ endValue (constants r) k a₀ := by
  have hlog := (logDensity_integral h e).1
  have hi := energyCost_integrable h e hr hv aLo_lt.le
  have hsum := energyCost_bound h e hr hv aLo_lt.le
  have hc : Integrable (costDensity s r hr) := by
    have hsub := hi.sub (hlog.const_mul a₀)
    have he : (energyCost s r hr a₀ - fun t => a₀ * logDensity s t) = costDensity s r hr := by
      funext t
      exact add_sub_cancel_right _ _
    rw [he] at hsub
    exact hsub
  refine ⟨hc,?_⟩
  rw [← integral_const_mul,← integral_add hc (hlog.const_mul a₀)]
  exact hsum.1

def finalBound (k : ℕ) (c : Coefficients) (spatial : ℝ) :=
  c.f₁ (P k)+c.f₂ (P k)+(c.d:ℝ)/1000+B*(1/2-88/100*lambda₀)+4/27*a₀*P k+spatial

theorem final_of_reduction (h : Dynamics s) (e : Ends s) (hr : (constants r).HasOrder k)
    (hv : Verified r (constants r).initial) {Z₂ spatial err : ℝ}
    (hlog : Z₂ ≤ (1-Real.exp (-2*(C^2*∫ t, logDensity s t)))/2)
    (hred : err ≤ B*Z₂+((constants r).d:ℝ)/1000+spatial+∫ t, costDensity s r hr t) :
    err ≤ finalBound k (constants r) spatial := by
  have hh := (cost_and_log h e hr hv).2
  unfold endValue at hh
  unfold finalBound
  linarith only [hh,log_tangent_scaled hlog,hred]

end
end HeunSpectralTrees.Finite.High
