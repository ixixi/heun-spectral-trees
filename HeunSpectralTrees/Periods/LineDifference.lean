module

public import HeunSpectralTrees.Periods.SlitOmega
public import HeunSpectralTrees.Periods.Segment
import Mathlib.Tactic.Ring

/-! # The period identity for the two branches on a nondegenerate segment -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set Complex Selection
open scoped Topology

variable {k : ℕ} {x y t b : ℂ} {μ : ProbabilityMeasure ℂ} {L R : ℂ → ℂ} {r : ℝ}

def sideEta (A : Operator k) (c t : ℂ) :=
  etaDensity k t (slitZ k c t) (slitY A c t)

def segmentAction (A : Operator k) (t b z : ℂ) :=
  sideAction A (t+b) t z - sideAction A (t-b) t z

theorem line_difference (A : Operator k) (ht : (A.Q k).eval t ≠ 0)
    (ht' : t ∈ segment ℝ x y) (hb : b ≠ 0) (hv : y-x = I*b)
    (hw : Tendsto A.spectralMeasure atTop (𝓝 μ))
    (h : convexHull ℝ ((A.Q k).rootSet ℂ) = segment ℝ x y)
    (hs : (μ : Measure ℂ).support = segment ℝ x y)
    (hr : 0 < r) (hl : AnalyticOnNhd ℂ L (ball t r)) (hu : AnalyticOnNhd ℂ R (ball t r))
    (hL : ∀ z ∈ ball t r, ((z-t)/b).re < 0 → cauchy μ z = L z)
    (hR : ∀ z ∈ ball t r, 0 < ((z-t)/b).re → cauchy μ z = R z) :
    AnalyticAt ℂ (segmentAction A t b) t ∧
    ∀ᶠ z in 𝓝 t,
      HasDerivAt (segmentAction A t b) (-(L z-R z)) z ∧
      (L z - R z = ∫ x, sideEta A (t+b) z x - sideEta A (t-b) z x ∂pathMeasure) ∧
      segmentAction A t b z =
        (∫ x, sideOmega A (t+b) z x - sideOmega A (t-b) z x ∂pathMeasure) -
          (slitLog (t-(t+b)) (z-(t+b)) - slitLog (t-(t-b)) (z-(t-b))) := by
  have hp := segment_line ht' hb hv
  have hq (z) (hz : z ∈ (A.Q k).rootSet ℂ) : ((z-t)/b).re = 0 :=
    hp _ (h ▸ subset_convexHull ℝ ((A.Q k).rootSet ℂ) hz)
  have hs' (z) (hz : z ∈ (μ : Measure ℂ).support) : ((z-t)/b).re = 0 :=
    hp _ (hs ▸ hz)
  have hq' (z) (hz : z ∈ (A.Q k).rootSet ℂ) : ((z-t)/(-b)).re = 0 := by
    rw [div_neg,neg_re,hq _ hz,neg_zero]
  have hm (z) (hz : z ∈ (μ : Measure ℂ).support) : ((z-t)/(-b)).re = 0 := by
    rw [div_neg,neg_re,hs' _ hz,neg_zero]
  have hleft := slit_side A ht (neg_ne_zero.mpr hb) hq' (.inl rfl)
  have hright := slit_side A ht hb hq (.inl rfl)
  have he : L =ᶠ[𝓝 t] sidePeriod A (t-(-b)) := by
    apply sidePeriod_germ A ht (neg_ne_zero.mpr hb) hw hq' hm (hl _ (mem_ball_self hr))
    filter_upwards [ball_mem_nhds t hr] with z hz
    rw [div_neg,neg_re,neg_pos]
    exact hL z hz
  have hf : R =ᶠ[𝓝 t] sidePeriod A (t-b) :=
    sidePeriod_germ A ht hb hw hq hs' (hu _ (mem_ball_self hr))
      (Eventually.mono (ball_mem_nhds t hr) fun _ hz => hR _ hz)
  rw [sub_neg_eq_add] at he hleft
  have hd : ∀ᶠ z in 𝓝 t, HasDerivAt (segmentAction A t b) (-(L z-R z)) z := by
    filter_upwards [he,hf,sideAction_derivative A hleft,sideAction_derivative A hright]
      with z hl₁ hr₁ hl₂ hr₂
    apply (hl₂.sub hr₂).congr_deriv
    rw [hl₁,hr₁]
    ring
  refine ⟨Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hd.mono fun _ h => h.differentiableAt),?_⟩
  have hsl (a : ℂ) : Tendsto (fun z => z-a) (𝓝 t) (𝓝 (t-a)) :=
    (continuousAt_id.sub continuousAt_const).tendsto
  filter_upwards [he,hf,hd,(hsl _).eventually (slitChart_eventually hleft),
    (hsl _).eventually (slitChart_eventually hright)] with z hz hz' hz'' hc he'
  obtain ⟨hi,hi'⟩ := slit_eta A hc
  obtain ⟨hj,hj'⟩ := slit_eta A he'
  exact ⟨hz'',by rw [hz,hz',← hi',← hj',← integral_sub hi hj]; rfl,
    (side_period_difference A t hc he').2⟩

end HeunSpectralTrees.Periods
