module

public import HeunSpectralTrees.Finite.HighChartEnds

@[expose] public section

/-! # Logarithmic derivatives of inverse charts at both ends -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Filter Set Topology
open scoped Real ComplexConjugate

noncomputable section

variable {V : Set ℂ} {G A : ℂ → ℂ} {k : ℕ}

theorem end_local {p : ℂ → Prop} (ho : IsOpen V)
    (h : ∀ᶠ w in endOf V atTop, p w) : ∀ᶠ w in endOf V atTop, ∀ᶠ z in 𝓝 w, p z := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (along_iff.mp h)
  filter_upwards [(along_re V atTop).eventually (eventually_gt_atTop b),along_mem V atTop]
    with w hw hv
  filter_upwards [ho.mem_nhds hv,continuous_re.continuousAt.eventually (lt_mem_nhds hw)]
    with z hz hz'
  exact hb _ hz'.le z rfl hz

theorem Models.apex_limit (hk : 0 < k) (ho : IsOpen V) (hv : V ⊆ slitPlane)
    (h : Models k V A) : Tendsto (orderAt A) (𝓝[V] 0) (𝓝 (apexPower k)) := by
  obtain ⟨G,hG,he⟩ := h.apex
  have hl := power_limit hk hv
  have ht := (hG.order.comp hl).const_mul (apexPower k)
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [hl.eventually (hG.1.eventually_analyticAt.filter_mono nhdsWithin_le_nhds),
    eventually_eventually_nhdsWithin.mpr he,self_mem_nhdsWithin] with w hw hh hw'
  rw [ho.nhdsWithin_eq hw'] at hh
  have hd := hw.differentiableAt.hasDerivAt.comp w
    (hasStrictDerivAt_cpow_const (c := apexPower k) (hv hw')).hasDerivAt
  have ha := (hd.congr_of_eventuallyEq (f₁ := A) hh).deriv
  have hn := slitPlane_ne_zero (hv hw')
  change apexPower k * orderAt G (w ^ apexPower k) = orderAt A w
  rw [orderAt,quotient,orderAt,quotient,ha,hh.self_of_nhds,cpow_sub _ _ hn,cpow_one]
  field_simp

theorem Models.cylinder_limit (ho : IsOpen V) (h : Models k V A) :
    Tendsto (quotient A) (endOf V atTop) (𝓝 1) := by
  obtain ⟨G,hG,he⟩ := h.cylinder
  have hl := exp_limit V
  apply (hG.order.comp hl).congr'
  filter_upwards [hl.eventually (hG.1.eventually_analyticAt.filter_mono nhdsWithin_le_nhds),
    hl.eventually hG.near,end_local ho he] with w hw hn hh
  have hd := hw.differentiableAt.hasDerivAt.comp w ((hasDerivAt_id' w).neg.cexp)
  have ha := ((hd.inv hn).congr_of_eventuallyEq (f₁ := A) hh).deriv
  change orderAt G (exp (-w)) = quotient A w
  rw [orderAt,quotient,quotient,ha,hh.self_of_nhds]
  simp only [Function.comp_apply,Pi.neg_apply]
  field_simp

end
end HeunSpectralTrees.Finite.High.Strip
