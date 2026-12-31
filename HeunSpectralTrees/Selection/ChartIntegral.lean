module

public import HeunSpectralTrees.Selection.ChartCircle
import Mathlib.Tactic.Linarith

/-!
# The potential agrees everywhere with its continuous representative
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Real Set
open scoped ENNReal

namespace HeunSpectralTrees.Selection

variable {μ : ProbabilityMeasure ℂ} {V : ℂ → ℝ}

theorem logKernel_integrable_identity (hμ : IsCompact (μ : Measure ℂ).support)
    (hV : Continuous V) (he : logKernel μ =ᵐ[volume] V) (z : ℂ) :
    (∀ᵐ x ∂(μ : Measure ℂ), x ≠ z) ∧
    Integrable (fun x ↦ log ‖z-x‖) (μ : Measure ℂ) ∧ logKernel μ z = V z := by
  let r := fun n : ℕ ↦ exp (-(n:ℝ))
  have hr (n : ℕ) : 0 < r n := exp_pos _
  have hlim : Tendsto r atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  let f := fun (n : ℕ) (x : ℂ) ↦ clippedLog (r n) (z-x)
  have hfc (n : ℕ) : Continuous (f n) :=
    (continuous_clippedLog (hr n)).comp (continuous_const.sub continuous_id)
  have hfi (n : ℕ) : Integrable (f n) (μ : Measure ℂ) := by
    have hi := (hfc n).continuousOn.integrableOn_compact (μ := (μ : Measure ℂ)) hμ
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem
      (s := (μ : Measure ℂ).support) (μ : Measure ℂ).support_mem_ae] at hi
  have hfa : Antitone f := by
    intro i j hij x
    exact log_le_log ((hr j).trans_le (le_max_left _ _))
      (max_le_max (exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hij))) le_rfl)
  have hft : Tendsto (fun n ↦ ∫ x, f n x ∂(μ : Measure ℂ)) atTop (𝓝 (V z)) := by
    have h := (Real.Continuous.circleAverage (c := z) hV).continuousAt.tendsto.comp hlim
    rw [circleAverage_zero] at h
    exact h.congr fun n ↦ (circle_center_logKernel hμ hV he z (hr n)).symm
  let g := fun (n : ℕ) (x : ℂ) ↦ ENNReal.ofReal (f 0 x - f n x)
  let G := fun x : ℂ ↦ ⨆ n, g n x
  have hg (n : ℕ) : Measurable (g n) :=
    ((hfc 0).measurable.sub (hfc n).measurable).ennreal_ofReal
  have hm : Monotone g := fun i j hij x ↦
    ENNReal.ofReal_le_ofReal (sub_le_sub_left (hfa hij x) _)
  have hG : Measurable G := .iSup hg
  have hfg : (∫⁻ x, G x ∂(μ : Measure ℂ)) ≠ ⊤ := by
    let b := fun n ↦ ∫⁻ x, g n x ∂(μ : Measure ℂ)
    have hb : Monotone b := fun i j hij ↦ lintegral_mono (hm hij)
    have hb' : Tendsto b atTop (𝓝 (ENNReal.ofReal
        ((∫ x, f 0 x ∂(μ : Measure ℂ)) - V z))) := by
      apply (ENNReal.tendsto_ofReal (hft.const_sub _)).congr
      intro n
      rw [← integral_sub (hfi 0) (hfi n)]
      exact ofReal_integral_eq_lintegral_ofReal ((hfi 0).sub (hfi n))
        (.of_forall fun x ↦ sub_nonneg.mpr (hfa (Nat.zero_le n) x))
    unfold G
    rw [lintegral_iSup hg hm, tendsto_nhds_unique (tendsto_atTop_iSup hb) hb']
    exact ENNReal.ofReal_ne_top
  have hne : ∀ᵐ x ∂(μ : Measure ℂ), x ≠ z := by
    filter_upwards [ae_lt_top hG hfg] with x hx
    rintro rfl
    obtain ⟨n,hn⟩ := exists_nat_gt (G x).toReal
    have hn' : g n x ≤ G x := le_iSup (fun n ↦ g n x) n
    have hf (i : ℕ) : f i x = -(i:ℝ) := by
      simp [f,clippedLog, max_eq_left (hr i).le,r]
    simp only [g,hf,Nat.cast_zero,neg_zero,zero_sub,neg_neg] at hn'
    exact hn.not_ge ((ENNReal.ofReal_le_iff_le_toReal hx.ne).mp hn')
  have ha : ∀ᵐ x ∂(μ : Measure ℂ), ∀ᶠ n in atTop, f n x = log ‖z-x‖ := by
    filter_upwards [hne] with x hx
    filter_upwards [hlim.eventually (gt_mem_nhds (norm_pos_iff.mpr
      (sub_ne_zero.mpr (Ne.symm hx))))] with n hn
    exact congrArg log (max_eq_right (le_of_lt hn))
  have hi : Integrable (fun x ↦ log ‖z-x‖) (μ : Measure ℂ) := by
    apply ((hfi 0).sub (integrable_toReal_of_lintegral_ne_top hG.aemeasurable hfg)).congr
    filter_upwards [ha] with x hx
    obtain ⟨n,hn⟩ := eventually_atTop.1 hx
    have h' : G x = g n x := by
      apply le_antisymm _ (le_iSup (fun n ↦ g n x) n)
      apply iSup_le
      intro j
      rcases le_total j n with h|h
      · exact hm h x
      · simp only [g,hn j h,hn n le_rfl,le_refl]
    change f 0 x - (G x).toReal = _
    rw [h',show g n x = ENNReal.ofReal (f 0 x - f n x) from rfl, ENNReal.toReal_ofReal
      (sub_nonneg.mpr (hfa (Nat.zero_le n) x)), sub_sub_cancel,hn n le_rfl]
  refine ⟨hne,hi,?_⟩
  exact tendsto_nhds_unique (integral_tendsto_of_tendsto_of_antitone hfi hi
    (.of_forall fun x _ _ hij ↦ hfa hij x) (ha.mono fun _ hx ↦ tendsto_const_nhds.congr'
      (EventuallyEq.symm hx))) hft

end HeunSpectralTrees.Selection
