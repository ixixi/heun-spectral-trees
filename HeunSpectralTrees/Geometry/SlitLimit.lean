module

public import HeunSpectralTrees.Geometry.InnerPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A normalized primitive for a perturbed inner form -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

theorem bounded_slit_limit {F f : ℂ → ℂ}
    (h : ∀ᶠ z in 𝓝[innerSlit] (1:ℂ), HasDerivAt F (f z) z ∧ ‖f z‖ ≤ 1) :
    ∃ w, Tendsto F (𝓝[innerSlit] 1) (𝓝 w) := by
  have : (𝓝[innerSlit] (1:ℂ)).NeBot := innerSlit_limit.neBot
  change ∃ w, Filter.map F (𝓝[innerSlit] 1) ≤ 𝓝 w
  apply cauchy_iff_exists_le_nhds.mp
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨R,hR,h⟩ := Metric.mem_nhdsWithin_iff.mp h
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
    have h₃ : ∀ y ∈ segment ℝ a x, HasDerivAt F (f y) y ∧ ‖f y‖ ≤ 1 := fun _ hy =>
      h ⟨mem_ball.mpr ((mem_closedBall.mp (h₂ hy).1).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hR))),(h₂ hy).2⟩
    rw [dist_eq_norm]
    have h₄ := (convex_segment a x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (h₃ y hy).1.hasDerivWithinAt) (fun y hy => (h₃ y hy).2) (left_mem_segment ℝ a x)
      (right_mem_segment ℝ a x)
    rw [one_mul,← dist_eq_norm x a] at h₄
    linarith [dist_triangle_right x a 1,mem_closedBall.mp hx.1,mem_closedBall.mp ha]
  refine ⟨F '' U,image_mem_map hu,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  linarith [h₁ x hx,h₁ y hy,dist_triangle_right (F x) (F y) (F a),
    show r ≤ ε/8 from min_le_right _ _]


variable {k m : ℕ} {H : ℂ → ℂ} {b : ℂ} {R : ℝ}

def innerPatch (R : ℝ) : Set ℂ := innerSlit ∩ ball 0 R

def perturbedForm (k m : ℕ) (H : ℂ → ℂ) (b w : ℂ) : ℂ :=
  innerForm k m w * H (b*w)

theorem innerPatch_limit (hR : 1 < R) : innerPatch R ∈ 𝓝[innerSlit] 1 := by
  refine inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (isOpen_ball.mem_nhds ?_))
  rwa [mem_ball,dist_zero_right,norm_one]

theorem perturbedForm_small (hk : 0 < k) (m : ℕ) (hc : ContinuousAt H b) :
    ∀ᶠ w in 𝓝[innerSlit] 1, ‖perturbedForm k m H b w‖ ≤ 1 := by
  have ha : (0:ℝ) < 1/(k:ℝ) := by positivity
  have h₀ : ContinuousAt (density k (X^m) 1) 1 :=
    ((continuousAt_id.sub continuousAt_const).div
      ((X:Polynomial ℂ)^m).continuous.continuousAt (by simp)).norm.rpow_const (Or.inr ha.le)
  have h₁ : Tendsto (fun w => H (b*w)) (𝓝 1) (𝓝 (H b)) := hc.tendsto.comp
    (by simpa only [Pi.mul_apply,id,mul_one] using! (continuous_const (y := b) |>.mul continuous_id).tendsto (1:ℂ))
  have ht := h₀.tendsto.mul h₁.norm
  rw [show density k (X^m) 1 1 = 0 by
    rw [density,sub_self,zero_div,norm_zero,Real.zero_rpow ha.ne'],zero_mul] at ht
  filter_upwards [self_mem_nhdsWithin,
    (ht.eventually (ge_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds] with w hw hu
  rw [perturbedForm,norm_mul,density_of_kth_power hk
    (innerForm_power hk m (Complex.slitPlane_ne_zero (innerSlit_sub hw)))]
  exact hu

end HeunSpectralTrees.Geometry
