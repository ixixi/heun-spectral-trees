module

public import HeunSpectralTrees.Finite.HighEnds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! # Whole-line integration of the derivative majorant -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Filter Topology Set

noncomputable section

theorem nonneg_primitive {f g : ℝ → ℝ} {m n : ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x) (hn : ∀ x, 0 ≤ g x)
    (hb : Tendsto f atBot (𝓝 m)) (ht : Tendsto f atTop (𝓝 n)) :
    Integrable g ∧ (∫ x, g x) = n-m := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hi : Integrable g := by
    refine integrable_of_intervalIntegral_norm_tendsto (n-m)
      (fun x => intervalIntegral.integrableOn_deriv_of_nonneg hc.continuousOn
        (fun t _ => hd t) (fun t _ => hn t))
      (tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ => -x) atTop atBot)
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop) ?_
    have he : ∀ x : ℝ, (∫ t in -x..x, ‖g t‖) = f x-f (-x) := by
      intro x
      simp only [Real.norm_of_nonneg (hn _)]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (intervalIntegral.intervalIntegrable_deriv_of_nonneg hc.continuousOn
          (fun t _ => hd t) (fun t _ => hn t))
    change Tendsto (fun x : ℝ => ∫ t in -x..x, ‖g t‖) atTop (𝓝 (n-m))
    simp only [he]
    exact ht.sub (hb.comp tendsto_neg_atTop_atBot)
  exact ⟨hi, integral_of_hasDerivAt_of_tendsto hd hi hb ht⟩

theorem integral_bound_of_primitive {f g w : ℝ → ℝ} {m n : ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x) (hn : ∀ x, 0 ≤ w x) (h : ∀ x, w x ≤ g x)
    (hb : Tendsto f atBot (𝓝 m)) (ht : Tendsto f atTop (𝓝 n)) :
    (∫ x, w x) ≤ n-m ∧ (AEStronglyMeasurable w volume → Integrable w) := by
  obtain ⟨hi,he⟩ := nonneg_primitive hd (fun x => (hn x).trans (h x)) hb ht
  constructor
  · exact (integral_mono_of_nonneg (ae_of_all _ hn) hi (ae_of_all _ h)).trans he.le
  · exact fun hw => hi.mono' hw (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hn x)]
      exact h x)

variable {k : ℕ} {s : ℝ → Profile k}

theorem probability (h : Dynamics s) (e : Ends s) :
    Integrable (fun x => (s x).F) ∧ (∫ x, (s x).F) = 1 := by
  have hh : ∀ t, HasDerivAt (fun x => -(s x).G) (s t).F t := by
    intro t
    have e := (h.dG t).neg
    rw [neg_neg] at e
    exact e
  simpa using nonneg_primitive hh (fun x => (s x).hF.le) e.G_bot.neg e.G_top.neg

def energyCost (s : ℝ → Profile k) (r : Fin 6) (hr : (constants r).HasOrder k)
    (a t : ℝ) := (s t).F*((s t).datum r hr).cost +
      a*((s t).p^2*(s t).u^2*(1-(s t).u)^2)

theorem energyCost_nonneg (s : ℝ → Profile k) (r : Fin 6) (hr : (constants r).HasOrder k)
    {a : ℝ} (ha : aLo ≤ a) (t : ℝ) : 0 ≤ energyCost s r hr a t := by
  have ha' : 0 ≤ a := le_trans (by unfold aLo B C; norm_num) ha
  exact add_nonneg (mul_nonneg (s t).hF.le ((s t).datum r hr).cost_nonneg)
    (mul_nonneg ha' (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))

theorem energyCost_bound (h : Dynamics s) (e : Ends s) {r : Fin 6}
    (hr : (constants r).HasOrder k) (hv : Verified r (constants r).initial)
    {a : ℝ} (ha : aLo ≤ a) :
    (∫ x, energyCost s r hr a x) ≤ endValue (constants r) k a ∧
      (AEStronglyMeasurable (energyCost s r hr a) volume → Integrable (energyCost s r hr a)) := by
  have h1 : ∀ t, energyCost s r hr a t ≤
      (s t).F*((s t).datum r hr).poly+(4/27*a)*((s t).p^2*(s t).u) := by
    intro t
    have h2 := Datum.differential_bound ((s t).bound_of_verified r hr hv) ha
    rw [(s t).datum_F,(s t).datum_u] at h2
    exact h2
  simpa using integral_bound_of_primitive (h.dPrimitive r hr a) (energyCost_nonneg s r hr ha)
    h1 (e.primitive_bot (constants r) a) (e.primitive_top (constants r) a)

end
end HeunSpectralTrees.Finite.High
