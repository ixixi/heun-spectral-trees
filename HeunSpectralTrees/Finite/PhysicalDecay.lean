module

public import HeunSpectralTrees.Finite.Physical
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! # Integrable bounds for the reciprocal of the physical coordinate -/

namespace HeunSpectralTrees.Finite.High.Strip.Models

open Complex Set Filter Topology

noncomputable section

variable {k : ℕ} {A : ℂ → ℂ} {V : Set ℂ}

theorem exponent (hk : 0 < k) : 1/P k ∈ Ioo (0:ℝ) 1 := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rw [P,div_div_eq_mul_div,one_mul]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem apex_bound (hk : 0 < k) (hv : V ⊆ {0}ᶜ) (h : Models k V A) :
    ∃ M > (0:ℝ), ∀ᶠ w in 𝓝[V] 0, ‖1/A w‖ ≤ M * ‖w‖ ^ (-(1/P k)) := by
  obtain ⟨G,hg,he⟩ := h.apex
  have hp : 0 < (apexPower k).re := (exponent hk).1
  have hn : apexPower k ≠ 0 := fun he => hp.ne' (by rw [he,zero_re])
  have hc := (continuousAt_cpow_const_of_re_pos (z := 0) (Or.inl le_rfl) hp).tendsto
  rw [zero_cpow hn] at hc
  have hl : Tendsto (fun w => w ^ apexPower k) (𝓝[V] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (cpow_ne_zero_iff_of_exponent_ne_zero hn).mpr (hv hw)
  have hb := (hg.slope.comp hl).norm.inv₀ (norm_ne_zero_iff.mpr hg.2.2)
  refine ⟨‖deriv G 0‖⁻¹ + 1,by positivity,?_⟩
  filter_upwards [hb.eventually (gt_mem_nhds (lt_add_one _)),he,self_mem_nhdsWithin]
    with w hw hw' hwv
  have hw0 : w ≠ 0 := hv hwv
  have hh := Real.rpow_pos_of_pos (norm_pos_iff.mpr hw0) (1/P k)
  rw [hw',norm_div,norm_one,Real.rpow_neg (norm_nonneg _),← div_eq_mul_inv,le_div_iff₀ hh]
  simp only [Function.comp_apply,norm_div,apexPower,norm_cpow_real,inv_div] at hw
  rw [one_div,mul_comm,← div_eq_mul_inv]
  exact hw.le

theorem far_bound (h : Models k V A) :
    ∃ M > (0:ℝ), ∀ᶠ w in endOf V atTop, ‖1/A w‖ ≤ M * Real.exp (-w.re) := by
  obtain ⟨G,hg,he⟩ := h.cylinder
  have hb := (hg.slope.comp (exp_limit V)).norm
  refine ⟨‖deriv G 0‖ + 1,by positivity,?_⟩
  filter_upwards [hb.eventually (gt_mem_nhds (lt_add_one _)),he] with w hw hw'
  simp only [Function.comp_apply,norm_div,norm_exp,neg_re] at hw
  rw [hw',one_div,inv_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).mp hw |>.le

end
end HeunSpectralTrees.Finite.High.Strip.Models
