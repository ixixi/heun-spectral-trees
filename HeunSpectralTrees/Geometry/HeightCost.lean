module

public import HeunSpectralTrees.Geometry.Chart
public import HeunSpectralTrees.Geometry.Subarc
import Mathlib.Tactic.Linarith

/-! # Height is bounded by length on every exterior subarc -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter MeasureTheory Metric
open scoped Topology Interval

variable {k : ℕ} {Q : Polynomial ℂ} {t z : ℂ}
variable {L : ℝ} {v : ℝ → ℂ}

/-- An integrated bound on a single portion of the curve. -/
theorem control_displacement (hv : IntervalIntegrable v volume 0 L)
    (hf : IntervalIntegrable (speed k Q t z v) volume 0 L)
    {a b M c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    (hM : 0 ≤ M) (hd : ∀ x ∈ Ioo a b, M ≤ c * density k Q t (position z v x)) :
    M * ‖position z v b - position z v a‖ ≤ c * ∫ x in a..b, speed k Q t z v x := by
  have hL := ha.trans (hab.trans hb)
  have hsub : [[a,b]] ⊆ [[(0 : ℝ),L]] := by
    rw [uIcc_of_le hab, uIcc_of_le hL]
    exact Icc_subset_Icc ha hb
  have hi : IntervalIntegrable v volume 0 a := hv.mono_set (by
    rw [uIcc_of_le ha, uIcc_of_le hL]; exact Icc_subset_Icc le_rfl (hab.trans hb))
  have hi' := hv.mono_set hsub
  have he : position z v b - position z v a = ∫ x in a..b, v x := by
    rw [position, position, add_sub_add_left_eq_sub, ←
      intervalIntegral.integral_add_adjacent_intervals hi hi', add_sub_cancel_left]
  rw [he]
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hab) hM).trans
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab (hi'.norm.const_mul M)
    ((hf.mono_set hsub).const_mul c) ?_
  intro x hx
  unfold speed
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd x hx) (norm_nonneg _)

/-- Continuous induction works for the integral of a merely integrable velocity.
In particular no piecewise smoothness restriction is imposed on competitors. -/
theorem height_le_cost_of_slope (hv : IntervalIntegrable v volume 0 L)
    (hf : IntervalIntegrable (speed k Q t z v) volume 0 L)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    {h : ℂ → ℝ}
    (hc : ∀ x ∈ Icc a b, ContinuousAt h (position z v x))
    (hub : ∀ x ∈ Icc a b, ∀ c : ℝ, 1 < c → ∃ M r : ℝ, 0 < M ∧ 0 < r ∧
      ∀ y ∈ ball (position z v x) r,
        h y - h (position z v x) ≤ M * ‖y - position z v x‖ ∧ M ≤ c * density k Q t y) :
    h (position z v b) - h (position z v a) ≤ ∫ x in a..b, speed k Q t z v x := by
  let f := speed k Q t z v
  let F := fun x : ℝ => ∫ y in a..x, f y
  let p := position z v
  have hL := ha.trans (hab.trans hb)
  have hpos : ContinuousOn p (Icc a b) :=
    (position_continuousOn z hL hv).mono (Icc_subset_Icc ha hb)
  have hcomp : ContinuousOn (fun x => h (p x)) (Icc a b) :=
    fun x hx => (hc x hx).comp_continuousWithinAt (hpos x hx)
  have hfi : IntervalIntegrable f volume a b := hf.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le hL]; exact Icc_subset_Icc ha hb)
  have hfcont : ContinuousOn F (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval' hfi left_mem_uIcc
  have claim (c : ℝ) (hc : 1 < c) : h (p b) - h (p a) ≤ c * F b := by
    let S := {x | h (p x) - h (p a) ≤ c * F x}
    have hs : IsClosed (S ∩ Icc a b) := by
      rw [inter_comm]
      exact isClosed_Icc.isClosed_le (hcomp.sub continuousOn_const)
        (continuousOn_const.mul hfcont)
    have hstart : a ∈ S := by simp [S,F]
    apply (hs.Icc_subset_of_forall_mem_nhdsWithin hstart _) (right_mem_Icc.mpr hab)
    rintro x ⟨hx,hax,hxb⟩
    have hx' : x ∈ Icc a b := ⟨hax,hxb.le⟩
    obtain ⟨M,r,hM,hr,hchart⟩ := hub x hx' c hc
    have hn : Icc a b ∈ 𝓝[>] x :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hxb)
        (fun _ hy => ⟨hax.trans hy.1.le,hy.2.le⟩)
    have ht : Tendsto p (𝓝[>] x) (𝓝 (p x)) :=
      (hpos x hx').mono_left (nhdsWithin_le_of_mem hn)
    obtain ⟨d,hd,hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (ht (ball_mem_nhds _ hr))
    filter_upwards [Ioo_mem_nhdsGT (show x < d from hd), Ioo_mem_nhdsGT hxb] with y hy hy'
    have he : F y = F x + ∫ u in x..y, f u := by
      have h₁ : IntervalIntegrable f volume a x := hfi.mono_set (by
        rw [uIcc_of_le hax,uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hxb.le)
      have h₂ : IntervalIntegrable f volume x y := hfi.mono_set (by
        rw [uIcc_of_le hy.1.le,uIcc_of_le hab]; exact Icc_subset_Icc hax hy'.2.le)
      exact (intervalIntegral.integral_add_adjacent_intervals h₁ h₂).symm
    have hl : h (p y) - h (p x) ≤ c * ∫ u in x..y, f u :=
      (hchart (p y) (hnear hy)).1.trans (control_displacement hv hf (ha.trans hax) hy.1.le
        (hy'.2.le.trans hb) hM.le (fun u hu => (hchart (p u)
          (hnear ⟨hu.1,hu.2.trans hy.2⟩)).2))
    change h (p x) - h (p a) ≤ c * F x at hx
    change h (p y) - h (p a) ≤ c * F y
    rw [he,mul_add]
    linarith
  have ht : Tendsto (fun c : ℝ => c * F b) (𝓝[>] 1) (𝓝 (1 * F b)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _
  rw [one_mul] at ht
  exact ge_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin fun c hc => claim c hc)

/-- In a flat coordinate the real part is bounded by length. -/
theorem height_le_cost (hv : IntervalIntegrable v volume 0 L)
    (hf : IntervalIntegrable (speed k Q t z v) volume 0 L)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    {h : ℂ → ℝ}
    (hreg : ∀ x ∈ Icc a b, HasEndChart (density k Q t) h (position z v x)) :
    h (position z v b) - h (position z v a) ≤ ∫ x in a..b, speed k Q t z v x :=
  height_le_cost_of_slope hv hf ha hab hb (fun x hx => (hreg x hx).continuousAt)
    (fun x hx _ hc => (hreg x hx).local_upper hc)

end HeunSpectralTrees.Geometry
