module

public import HeunSpectralTrees.Periods.SlitAction
public import HeunSpectralTrees.Periods.RotatePeriod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Finite differences of two radial actions with common cutoff -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set Complex
open scoped Topology

variable {k : ℕ} {t c d t₀ : ℂ} {x : ℝ}

def sideRegular (A : Operator k) (c t : ℂ) :=
  slitRegular k ((A.translate c).Q k).roots (t-c)

def sideOmega (A : Operator k) (c t : ℂ) :=
  omegaDensity (slitZ k c t) (slitY A c t)

theorem sideRegular_integrable (A : Operator k)
    (h : slitChart ((A.translate c).Q k).roots (t-c)) :
    Integrable (sideRegular A c t) pathMeasure := by
  have hc : ContinuousOn (sideRegular A c t) (Icc (0:ℝ) 1) := fun x hx =>
    ((slit_continuity k h hx).1.comp' (f := fun x => (t-c,x))
      (by fun_prop : ContinuousAt _ x)).continuousWithinAt
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem sideOmega_eq (A : Operator k)
    (h : slitChart ((A.translate c).Q k).roots (t-c)) (hx : x ∈ Ioo (0:ℝ) 1) :
    sideOmega A c t x = sideRegular A c t x + (k:ℂ)*(x:ℂ)^k/(1-(x:ℂ)^k) := by
  rw [sideOmega,omegaDensity,(slit_pullback A h hx).2,sideRegular,
    slitRegular_eq k h.1 (slit_inv_ne A.pos hx),slitBranch,slitFactor,div_eq_mul_inv]
  ring

theorem side_period_difference (A : Operator k) (t₀ : ℂ)
    (hc : slitChart ((A.translate c).Q k).roots (t-c))
    (hd : slitChart ((A.translate d).Q k).roots (t-d)) :
    Integrable (fun x => sideOmega A c t x - sideOmega A d t x) pathMeasure ∧
    sideAction A c t₀ t - sideAction A d t₀ t =
      (∫ x, sideOmega A c t x - sideOmega A d t x ∂pathMeasure) -
        (slitLog (t₀-c) (t-c) - slitLog (t₀-d) (t-d)) := by
  have he : (fun x => sideOmega A c t x - sideOmega A d t x) =ᵐ[pathMeasure]
      fun x => sideRegular A c t x - sideRegular A d t x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
    rw [sideOmega_eq A hc hx,sideOmega_eq A hd hx,add_sub_add_right_eq_sub]
  have hi := sideRegular_integrable A hc
  have hj := sideRegular_integrable A hd
  refine ⟨(hi.sub hj).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub hi hj,sideAction,sideAction,slitFinite,slitFinite]
  unfold sideRegular
  ring

theorem sideLog_end (hk : 0 < k) (hc : t-c ≠ 0) (hd : t-d ≠ 0)
    (hc' : t₀-c ≠ 0) (hd' : t₀-d ≠ 0) :
    Tendsto (fun x => slitZ k c t x / slitZ k d t x) (𝓝[<] 1)
      (𝓝 (exp (slitLog (t₀-c) (t-c) - slitLog (t₀-d) (t-d)))) := by
  rw [exp_sub,slitLog_exp hc' hc,slitLog_exp hd' hd]
  let w := fun x : ℝ => 1-(x:ℂ)^k
  have hi : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa only [ofReal_one] using
      (continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have hw : Tendsto w (𝓝[<] 1) (𝓝 0) := by
    simpa [w] using (tendsto_const_nhds (x := (1:ℂ))).sub (hi.pow k)
  have hu (a : ℂ) : Tendsto (fun x => slitZ k a t x * w x) (𝓝[<] 1) (𝓝 (t-a)) := by
    have hn := (tendsto_const_nhds (x := t-a)).add (hw.const_mul a)
    rw [mul_zero,add_zero] at hn
    apply hn.congr'
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
    dsimp only [w]
    rw [slitZ,inv_div,add_mul,div_mul_cancel₀ _ (slit_inv_ne hk hx)]
  apply ((hu c).div (hu d) hd).congr'
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with x hx
  exact mul_div_mul_right _ _ (slit_inv_ne hk hx)

end HeunSpectralTrees.Periods
