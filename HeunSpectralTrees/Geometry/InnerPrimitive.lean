module

public import HeunSpectralTrees.Geometry.InnerForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normalized primitive on the principal slit -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {F : ℂ → ℂ}

theorem innerSlit_limit : Tendsto (fun r : ℝ => 1+(r:ℂ)) (𝓝[>] 0) (𝓝[innerSlit] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [Complex.ofReal_zero,add_zero] using
      ((Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).const_add 1
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change 1+(r:ℂ)-1 ∈ Complex.slitPlane
    rw [add_sub_cancel_left]
    exact Or.inl hr

theorem innerForm_bound (hk : 0 < k) (m : ℕ) :
    ∀ᶠ z in 𝓝[innerSlit] (1:ℂ), ‖innerForm k m z‖ ≤ 1 := by
  have h₁ : ((X:Polynomial ℂ)^m).eval 1 ≠ 0 := by simp
  have hc : ContinuousAt (density k (X^m) 1) 1 :=
    ((continuousAt_id.sub continuousAt_const).div
      ((X:Polynomial ℂ)^m).continuous.continuousAt h₁).norm.rpow_const (Or.inr (by positivity))
  have h₂ : density k (X^m) 1 1 < 1 := by
    rw [density,sub_self,zero_div,norm_zero,
      Real.zero_rpow (by positivity : 1/(k:ℝ) ≠ 0)]
    exact zero_lt_one
  filter_upwards [self_mem_nhdsWithin,
    (hc.eventually (ge_mem_nhds h₂)).filter_mono nhdsWithin_le_nhds] with z hz hu
  rw [density_of_kth_power hk (innerForm_power hk m (Complex.slitPlane_ne_zero (innerSlit_sub hz)))]
  exact hu

theorem inner_primitive_limit (hk : 0 < k)
    (hF : ∀ z ∈ innerSlit, HasDerivAt F (innerForm k m z) z) :
    ∃ w, Tendsto F (𝓝[innerSlit] 1) (𝓝 w) := by
  have : (𝓝[innerSlit] (1:ℂ)).NeBot := innerSlit_limit.neBot
  change ∃ w, Filter.map F (𝓝[innerSlit] 1) ≤ 𝓝 w
  apply cauchy_iff_exists_le_nhds.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨R,hR,h⟩ := Metric.mem_nhdsWithin_iff.mp (innerForm_bound hk m)
  let r := min (R/2) (ε/8)
  have hr : 0 < r := lt_min (half_pos hR) (by positivity)
  let a := 1+(r:ℂ)
  have ha : a ∈ closedBall (1:ℂ) r := by
    rw [mem_closedBall,dist_eq_norm,show a-1 = (r:ℂ) by unfold a; ring,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  let U := closedBall (1:ℂ) r ∩ innerSlit
  have hu : U ∈ 𝓝[innerSlit] 1 :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr)) self_mem_nhdsWithin
  have h₁ (x : ℂ) (hx : x ∈ U) : dist (F x) (F a) ≤ 2*r := by
    have h₂ : segment ℝ a x ⊆ U := subset_inter ((convex_closedBall (1:ℂ) r).segment_subset ha hx.1)
      ((star_innerSlit hr).segment_subset hx.2)
    have h₃ : ∀ y ∈ segment ℝ a x, ‖innerForm k m y‖ ≤ 1 := fun _ hy =>
      h ⟨mem_ball.mpr ((mem_closedBall.mp (h₂ hy).1).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hR))),(h₂ hy).2⟩
    rw [dist_eq_norm]
    have h₄ := (convex_segment a x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hF y (h₂ hy).2).hasDerivWithinAt) h₃ (left_mem_segment ℝ a x)
      (right_mem_segment ℝ a x)
    rw [one_mul,← dist_eq_norm x a] at h₄
    linarith [dist_triangle_right x a 1,mem_closedBall.mp hx.1,mem_closedBall.mp ha]
  refine ⟨F '' U,image_mem_map hu,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  linarith [h₁ x hx,h₁ y hy,dist_triangle_right (F x) (F y) (F a),
    show r ≤ ε/8 from min_le_right _ _]

theorem inner_primitive (hk : 0 < k) (m : ℕ) :
    ∃ F : ℂ → ℂ, (∀ z ∈ innerSlit, HasDerivAt F (innerForm k m z) z) ∧
      Tendsto F (𝓝[innerSlit] 1) (𝓝 0) := by
  obtain ⟨F,hF⟩ := innerForm_exact k m
  obtain ⟨w,hw⟩ := inner_primitive_limit hk hF
  refine ⟨fun z => F z - w,fun z hz => (hF z hz).sub_const w,?_⟩
  simpa only [sub_self] using hw.sub_const w

end HeunSpectralTrees.Geometry
