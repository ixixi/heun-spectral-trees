module

public import HeunSpectralTrees.Periods.EndEta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Evaluating the differential period on a shortest ray near infinity -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set Bornology
open scoped Topology

variable {k : ℕ} {t : ℂ} {Q : ℂ[X]} {γ : ℝ → ℂ}

theorem terminal_eta (hγ : Geometry.IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (hi : IntegrableOn (fun s => 1/(γ s-t)) (Ioi 0)) :
    ∀ᶠ R in atTop,
      endC k Q (γ R)⁻¹ t = (k:ℂ)⁻¹ * ∫ s in Ioi R, 1/(γ s-t) := by
  obtain ⟨r,P,hr,h₀,hP⟩ := tail_primitive hk hQ t
  have he := tendsto_norm_atTop_iff_cobounded.mp (hγ.escape hk hd hQ hm)
  have hw : Tendsto (fun R => (γ R)⁻¹) atTop (𝓝 0) := tendsto_inv₀_cobounded.comp he
  have hc := ((hP _ (mem_ball_self hr)).continuousAt.tendsto.comp hw).neg
  rw [h₀,neg_zero] at hc
  let f : ℝ → ℂ := fun s => -P ((γ s)⁻¹)
  have hs : ∀ᶠ s in atTop, 0 < s ∧ γ s ≠ 0 ∧ ‖(γ s)⁻¹‖ < r ∧
      HasDerivAt f (1/(γ s-t)) s := by
    filter_upwards [eventually_gt_atTop 0,he.eventually (eventually_ne_cobounded 0),
      hw.eventually (ball_mem_nhds (0:ℂ) hr),hγ.end_velocity hk hd hQ hm,
      hw.eventually (end_agree hk hQ t)] with s h₁ hn hb hv hu
    refine ⟨h₁,hn,by rwa [dist_zero_right] at hb,?_⟩
    have ht := sub_ne_zero.mpr (hγ.regular hk hd hm h₁).1
    apply (((hP _ hb).comp s (hv.1.inv hn)).neg).congr_deriv
    have hvel := hv.2
    rw [hv.1.deriv] at hvel
    have hne := left_ne_zero_of_mul (hvel.trans_ne one_ne_zero)
    rw [tailForm,hu,show 1-t*(γ s)⁻¹=(γ s-t)/γ s by field_simp,
      show Geometry.endFactor k Q t (γ s)⁻¹ = Geometry.endDifferential k Q t (γ s) * γ s
        from (div_mul_cancel₀ _ hn).symm]
    field_simp
  obtain ⟨a,ha⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop a] with R hR
  obtain ⟨hr₀,hn,hb,_⟩ := ha R hR
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (a := R)
    (fun s hs => (ha s (hR.trans hs)).2.2.2)
    (hi.mono_set (Ioi_subset_Ioi hr₀.le)) hc
  rw [tail_value (inv_ne_zero hn) hb h₀ hP,hh,zero_sub]
  simp [f]

end HeunSpectralTrees.Periods
