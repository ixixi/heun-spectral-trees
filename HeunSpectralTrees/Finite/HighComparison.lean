module

public import HeunSpectralTrees.Finite.HighIntegral

@[expose] public section

/-! # Comparison with an integrable function and a signed derivative -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Set Filter Topology

theorem integral_compare {f g K dK : ℝ → ℝ} {b t : ℝ}
    (hf : LocallyIntegrable f volume) (hn : ∀ x, 0 ≤ f x) (hg : Integrable g)
    (hd : ∀ x, HasDerivAt K (dK x) x)
    (hb : Tendsto K atBot (𝓝 b)) (ht : Tendsto K atTop (𝓝 t))
    (h : ∀ x, f x ≤ g x + dK x) :
    Integrable f ∧ (∫ x, f x) ≤ (∫ x, g x) + (t-b) := by
  have hneg : Tendsto (fun x : ℝ => -x) atTop atBot := tendsto_neg_atTop_atBot
  have hid : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
  have hlim := (intervalIntegral_tendsto_integral hg hneg hid).add (ht.sub (hb.comp hneg))
  have hle : ∀ᶠ a : ℝ in atTop, (∫ x in -a..a, f x) ≤ (∫ x in -a..a, g x) + (K a-K (-a)) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
    have haa : -a ≤ a := by linarith
    have hi := hf.integrableOn_isCompact (isCompact_Icc (a := -a) (b := a))
    have hc : Continuous K := continuous_iff_continuousAt.2 (fun x => (hd x).continuousAt)
    rw [add_comm,← sub_le_iff_le_add,← intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le haa).mpr hi) hg.intervalIntegrable]
    exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le haa hc.continuousOn
      (fun x _ => (hd x).hasDerivWithinAt) (hi.sub hg.integrableOn)
      (fun x _ => sub_le_iff_le_add'.mpr (h x))
  let s := (∫ x, g x) + (t-b)
  have hfi : Integrable f := by
    refine (aecover_Ioc hneg hid).integrable_of_integral_bounded_of_nonneg_ae (s+1)
      (fun _ => (hf.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      (ae_of_all _ hn) ?_
    filter_upwards [hle,hlim.eventually_lt_const (show s < s+1 by linarith),
      eventually_ge_atTop (0:ℝ)] with a hl hu ha
    rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a)] at hl
    exact hl.trans hu.le
  exact ⟨hfi,le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral hfi hneg hid) hlim hle⟩

end HeunSpectralTrees.Finite.High
