module

public import HeunSpectralTrees.Periods.SlitLift
public import HeunSpectralTrees.Periods.SlitGerm
import Mathlib.Tactic.Ring

/-! # Normalization of the lift and its continuous differentiated integral -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set Complex
open scoped Topology

variable {k : ℕ} {t c : ℂ} {M : Multiset ℂ}

theorem slit_ends (A : Operator k) (h : slitChart ((A.translate c).Q k).roots (t-c)) :
    slitZ k c t 0 = t ∧ slitY A c t 0 = 0 ∧
    Tendsto (slitZ k c t) (𝓝[<] 1) (cobounded ℂ) ∧
    Tendsto (fun x => slitZ k c t x * slitY A c t x) (𝓝[<] 1) (𝓝 1) := by
  let w := fun x : ℝ => (1-(x:ℂ)^k)/(t-c)
  let M := ((A.translate c).Q k).roots
  have hi : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa only [ofReal_one] using
      (continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have hw : Tendsto w (𝓝[<] 1) (𝓝 0) := by
    simpa [w] using ((tendsto_const_nhds (x := (1:ℂ))).sub (hi.pow k)).div_const (t-c)
  have hne : ∀ᶠ x in 𝓝[<] (1:ℝ), w x ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
    exact div_ne_zero (slit_inv_ne A.pos hx) h.1
  have hex : Tendsto w (𝓝[<] 1) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨hw,hne⟩
  refine ⟨by simp [slitZ,zero_pow A.pos.ne'],by simp [slitY],
    (tendsto_add_const_cobounded c).comp (tendsto_inv₀_nhdsNE_zero.comp hex),?_⟩
  have hg := hi.div ((radialProduct_near k M).comp hw) one_ne_zero
  have hc := ((tendsto_const_nhds (x := (1:ℂ))).add (hw.mul_const c)).mul hg
  rw [zero_mul,add_zero,div_one,one_mul] at hc
  apply hc.congr'
  filter_upwards [hne] with x hx
  change (1+w x*c)*(x/radialProduct k M (w x)) =
    ((w x)⁻¹+c)*(((x:ℂ)/radialProduct k M (w x))*w x)
  rw [← mul_assoc,mul_right_comm,add_mul (w x)⁻¹,inv_mul_cancel₀ hx,mul_comm c]

theorem slit_eta (A : Operator k) (h : slitChart ((A.translate c).Q k).roots (t-c)) :
    Integrable (etaDensity k t (slitZ k c t) (slitY A c t)) pathMeasure ∧
    (∫ x, etaDensity k t (slitZ k c t) (slitY A c t) x ∂pathMeasure) = sidePeriod A c t := by
  let M := ((A.translate c).Q k).roots
  have hc : ContinuousOn (fun x : ℝ => slitDensity k M (t-c,x)) (Icc (0:ℝ) 1) := by
    intro x hx
    obtain ⟨ha,hn⟩ := slit_factor_regular k h hx
    have hd : AnalyticAt ℂ (slitDensity k M) (t-c,(x:ℂ)) :=
      (analyticAt_fst.mul ha).inv (mul_ne_zero h.1 hn)
    exact (hd.continuousAt.comp' (f := fun x : ℝ => (t-c,(x:ℂ)))
      (by fun_prop : ContinuousAt _ x)).continuousWithinAt
  have he : etaDensity k t (slitZ k c t) (slitY A c t) =ᵐ[pathMeasure]
      fun x => slitDensity k M (t-c,x) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
    exact (slit_pullback A h hx).1
  exact ⟨((hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr he.symm,
    integral_congr_ae he⟩

end HeunSpectralTrees.Periods
