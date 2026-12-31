module

public import HeunSpectralTrees.Geometry.HeightCost
public import HeunSpectralTrees.Geometry.Topology
import Mathlib.Tactic.Linarith

/-! # Lower length bound in a flat coordinate on an arbitrary open set -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter MeasureTheory Metric
open scoped Topology Interval

variable {k : ℕ} {Q : Polynomial ℂ} {t z x y : ℂ} {F : ℂ → ℂ}

/-- The differential has norm equal to the positive density at this point. -/
def IsFlatAt (ρ : ℂ → ℝ) (F : ℂ → ℂ) (z : ℂ) : Prop :=
  0 < ρ z ∧ ContinuousAt ρ z ∧ ∃ d : ℂ, HasDerivAt F d z ∧ ‖d‖ = ρ z

theorem IsFlatAt.rotate {ρ : ℂ → ℝ} (hF : IsFlatAt ρ F z) {a : ℂ} (ha : ‖a‖ = 1) :
    HasEndChart ρ (fun x => (a * F x).re) z := by
  obtain ⟨hp,hc,d,hd,he⟩ := hF
  refine ⟨hp,hc,fun x => a * F x,a * d,hd.const_mul a,?_,?_⟩
  · rw [norm_mul,ha,one_mul,he]
  · exact Eventually.of_forall (fun _ => rfl)

theorem IsFlatAt.continuousAt {ρ : ℂ → ℝ} (hF : IsFlatAt ρ F z) : ContinuousAt F z := by
  obtain ⟨_,_,d,hd,_⟩ := hF
  exact hd.continuousAt

theorem rotate_to_real (v : ℂ) : ∃ a : ℂ, ‖a‖ = 1 ∧ a * v = (‖v‖ : ℂ) := by
  by_cases hv : v = 0
  · exact ⟨1,by simp,by simp [hv]⟩
  refine ⟨(‖v‖:ℂ)/v,?_,div_mul_cancel₀ _ hv⟩
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hv)]

/-- Every admissible curve contained in the chart bounds the chord
in the image. The real direction is chosen after fixing both endpoints. -/
theorem flat_chord_le_cost {v : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hv : IntervalIntegrable v volume 0 T)
    (hf : IntervalIntegrable (speed k Q t x v) volume 0 T)
    (hreg : ∀ s ∈ Icc 0 T, IsFlatAt (density k Q t) F (position x v s)) :
    ‖F (position x v T) - F x‖ ≤ ∫ s in (0:ℝ)..T, speed k Q t x v s := by
  obtain ⟨a,ha,he⟩ := rotate_to_real (F (position x v T) - F x)
  have hh := height_le_cost hv hf le_rfl hT le_rfl (fun s hs => (hreg _ hs).rotate ha)
  rw [position_zero,← Complex.sub_re,← mul_sub,he,Complex.ofReal_re] at hh
  exact hh

theorem distanceTo_prefix {v : ℝ → ℂ} {T : ℝ}
    (hv : IntervalIntegrable v volume 0 T)
    (hf : IntervalIntegrable (speed k Q t x v) volume 0 T)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    distanceTo k Q t x {position x v s} ≤ ∫ u in (0:ℝ)..T, speed k Q t x v u := by
  have h := subarc_cost hv hf le_rfl hs.1 hs.2
  rw [position_zero] at h
  exact (distanceTo_le k Q t h).trans (intervalIntegral.integral_mono_interval
    le_rfl hs.1 hs.2 (Eventually.of_forall fun u =>
      mul_nonneg (density_nonneg k Q t (position x v u)) (norm_nonneg (v u))) hf)

/-- A path too short to pay for a detour out of a fixed ball lies within
the chart for its entire duration. -/
theorem flat_chord_le_distance (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    {δ : ℝ} (hreg : ∀ w, distanceTo k Q t z {w} < δ → IsFlatAt (density k Q t) F w)
    (hsmall : distanceTo k Q t z {x} + ‖F y - F x‖ ≤ δ) :
    ‖F y - F x‖ ≤ distanceTo k Q t x {y} := by
  apply le_csInf (pathCosts_nonempty hk hd hm t x y)
  rintro u ⟨T,v,hT,hv,hfin,hf,he⟩
  have hfinish : position x v T = y := mem_singleton_iff.mp hfin
  change IntervalIntegrable (speed k Q t x v) volume 0 T at hf
  rw [← hfinish,he]
  by_contra! h
  apply h.not_ge
  apply flat_chord_le_cost hT hv hf
  intro s hs
  apply hreg
  apply (distanceTo_triangle hk hd hm t z x _).trans_lt
  rw [← hfinish] at hsmall
  exact (add_lt_add_right ((distanceTo_prefix hv hf hs).trans_lt h) _).trans_le hsmall

/-- A uniform lower estimate for all pairs near the centre, in a
single flat coordinate. -/
theorem flat_lower (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hF : ∀ᶠ x in 𝓝 z, IsFlatAt (density k Q t) F x) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z,z), ‖F p.2 - F p.1‖ ≤ distanceTo k Q t p.1 {p.2} := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hF
  obtain ⟨δ,hδ,hexit⟩ := positive_exit_cost k hQ t z hr
  have hreg (w) (hw : distanceTo k Q t z {w} < δ) : IsFlatAt (density k Q t) F w := by
    apply hball w
    rw [mem_ball,dist_eq_norm]
    exact lt_of_not_ge fun h => hw.not_ge
      (le_csInf (pathCosts_nonempty hk hd hm t z w) (hexit w h))
  have hc := hF.self_of_nhds.continuousAt
  have hD : Continuous (fun p : ℂ × ℂ => distanceTo k Q t z {p.1}) :=
    (continuous_distanceTo hk hd hm t).comp (continuous_const.prodMk continuous_fst)
  have hcont : ContinuousAt (fun p : ℂ × ℂ =>
      distanceTo k Q t z {p.1} + ‖F p.2 - F p.1‖) (z,z) :=
    hD.continuousAt.add ((hc.comp continuous_snd.continuousAt).sub
      (hc.comp continuous_fst.continuousAt)).norm
  have hh : distanceTo k Q t z {z} + ‖F z - F z‖ < δ := by
    simpa [distanceTo_self] using hδ
  filter_upwards [hcont.eventually (gt_mem_nhds hh)] with p hp
  exact flat_chord_le_distance hk hd hm hreg hp.le

end HeunSpectralTrees.Geometry
