module

public import HeunSpectralTrees.Geometry.Primitive
public import HeunSpectralTrees.Geometry.LevelBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local flat coordinates on the cylindrical end -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ}

/-- In a flat chart the height differs from the real part by a constant. -/
def HasEndChart (ρ h : ℂ → ℝ) (x : ℂ) : Prop :=
  0 < ρ x ∧ ContinuousAt ρ x ∧ ∃ (F : ℂ → ℂ) (d : ℂ),
    HasDerivAt F d x ∧ ‖d‖ = ρ x ∧
    ∀ᶠ y in 𝓝 x, h y - h x = (F y - F x).re

theorem end_chart (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (t : ℂ) :
    ∃ R, endRadius Q t < R ∧ ∀ x : ℂ, R < ‖x‖ →
      HasEndChart (density k Q t) (endHeight k Q t) x := by
  obtain ⟨A,P,hA,hP⟩ := endHeight_primitive hd hQ t
  let R := max A (endRadius Q t + 1)
  refine ⟨R, lt_of_lt_of_le (lt_add_one _) (le_max_right _ _), fun x hx => ?_⟩
  have hAx := (le_max_left _ _).trans_lt hx
  have hRx := (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)).trans hx
  have hx₀ := norm_pos_iff.mp (hA.trans hAx)
  have hq := eval_ne_zero_outside hQ.ne_zero hRx.le
  have ht : t ≠ x := by
    have h₁ := sum_norm_nonneg Q.roots
    unfold endRadius at hRx
    intro he
    rw [he] at hRx
    linarith
  have hpos : 0 < density k Q t x :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr ht.symm) hq)) _
  have hct : ContinuousAt (density k Q t) x :=
    (((continuousAt_id.sub continuousAt_const).div Q.continuous.continuousAt hq).norm).rpow_const
      (Or.inr (by positivity))
  let F := fun y : ℂ => Complex.log (y / x) + -P y⁻¹
  let d := endFactor k Q t x⁻¹ / x
  refine ⟨hpos,hct,F,d,?_,?_,?_⟩
  · have hc : HasDerivAt (fun y : ℂ => y / x) (1 / x) x :=
      (hasDerivAt_id' x).div_const x
    have hl := hc.clog (by simp [hx₀, Complex.one_mem_slitPlane])
    have hh := hl.add (hP x hAx).2
    rw [div_self hx₀, div_one, ← add_div, show 1 + (endFactor k Q t x⁻¹ - 1) =
      endFactor k Q t x⁻¹ by ring] at hh
    exact hh
  · unfold d
    rw [norm_div, norm_endFactor hk hd t hx₀, mul_div_cancel_left₀ _
      (norm_ne_zero_iff.mpr hx₀)]
  · filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hAx)] with y hy
    have hy₀ := norm_ne_zero_iff.mpr (norm_pos_iff.mp (hA.trans hy))
    rw [(hP y hy).1, (hP x hAx).1]
    unfold F
    rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.log_re, norm_div,
      Real.log_div hy₀ (norm_ne_zero_iff.mpr hx₀), div_self hx₀, Complex.log_one, Complex.zero_re]
    ring

variable {ρ h : ℂ → ℝ} {x : ℂ}

theorem HasEndChart.continuousAt (hc : HasEndChart ρ h x) : ContinuousAt h x := by
  obtain ⟨_,_,F,d,hd,_,he⟩ := hc
  have hh : ContinuousAt (fun y => h x + (F y - F x).re) x :=
    continuousAt_const.add (Complex.continuous_re.continuousAt.comp'
      (hd.continuousAt.sub continuousAt_const))
  apply hh.congr_of_eventuallyEq
  filter_upwards [he] with y hy
  linarith

/-- For a factor c > 1, the slope from x is bounded by c times the
density anywhere in the same small ball. -/
theorem HasEndChart.local_upper (hc : HasEndChart ρ h x) {c : ℝ} (hc' : 1 < c) :
    ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ ∀ y ∈ ball x r,
      h y - h x ≤ M * ‖y-x‖ ∧ M ≤ c * ρ y := by
  obtain ⟨hp,hρ,F,d,hd,hnd,he⟩ := hc
  obtain ⟨M,hm,hM⟩ := exists_between (show ρ x < c * ρ x by simpa using
    (mul_lt_mul_of_pos_right hc' hp))
  have hs : ContinuousAt (dslope F x) x := continuousAt_dslope_same.mpr hd.differentiableAt
  have hx : ‖dslope F x x‖ < M := by rw [dslope_same, hd.deriv, hnd]; exact hm
  have h₁ := hs.norm.eventually (gt_mem_nhds hx)
  have h₂ := (hρ.const_mul c).eventually (lt_mem_nhds hM)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp (he.and (h₁.and h₂))
  refine ⟨M,r,hp.trans hm,hr,fun y hy => ?_⟩
  obtain ⟨he',h₁',h₂'⟩ := hball y hy
  refine ⟨?_,h₂'.le⟩
  rw [he']
  apply (Complex.re_le_norm _).trans
  rw [← sub_smul_dslope F x y, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right h₁'.le (norm_nonneg _)

/-- A short chord in the positive real direction of the flat chart gains
height at a rate strictly greater than the cost divided by c. -/
theorem HasEndChart.local_ascent (hc : HasEndChart ρ h x) {c : ℝ} (hc' : 1 < c) :
    ∃ (v : ℂ) (M r : ℝ), ‖v‖ = 1 ∧ 0 < M ∧ 0 < r ∧
      (∀ y ∈ ball x r, ρ y ≤ M) ∧
      ∀ s : ℝ, 0 < s → s < r → M * s < c * (h (x + (s:ℂ)*v) - h x) := by
  obtain ⟨hp,hρ,F,d,hd,hnd,he⟩ := hc
  obtain ⟨M,hm,hM⟩ := exists_between (show ρ x < c * ρ x by simpa using
    (mul_lt_mul_of_pos_right hc' hp))
  let v := (ρ x : ℂ) / d
  have hd₀ : d ≠ 0 := norm_pos_iff.mp (hp.trans_eq hnd.symm)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, hnd, div_self hp.ne']
  have hs : ContinuousAt (dslope F x) x := continuousAt_dslope_same.mpr hd.differentiableAt
  have hg : ContinuousAt (fun y => c * (v * dslope F x y).re) x :=
    (Complex.continuous_re.continuousAt.comp' (hs.const_mul v)).const_mul c
  have hx : M < c * (v * dslope F x x).re := by
    unfold v
    rw [dslope_same, hd.deriv, div_mul_cancel₀ _ hd₀, Complex.ofReal_re]
    exact hM
  have h₁ := hg.eventually (lt_mem_nhds hx)
  have h₂ := hρ.eventually (gt_mem_nhds hm)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp (he.and (h₁.and h₂))
  refine ⟨v,M,r,hv,hp.trans hm,hr,fun y hy => (hball y hy).2.2.le,fun s hs' hsr => ?_⟩
  let y := x + (s:ℂ)*v
  have hy : y ∈ ball x r := by
    simp only [mem_ball, dist_eq_norm, y, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs', hv, mul_one]
    exact hsr
  change M * s < c * (h y - h x)
  rw [(hball y hy).1, ← sub_smul_dslope F x y, smul_eq_mul, show y-x = (s:ℂ)*v from
    add_sub_cancel_left _ _, mul_assoc, Complex.re_ofReal_mul]
  have hh := mul_lt_mul_of_pos_right (hball y hy).2.1 hs'
  rwa [mul_assoc, mul_comm (v * dslope F x y).re] at hh

end HeunSpectralTrees.Geometry
