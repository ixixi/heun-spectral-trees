module

public import HeunSpectralTrees.Selection.LineContinuation
import Mathlib.Tactic.Linarith

/-!
# Propagation from a patch to a connected joint domain
-/

@[expose] public noncomputable section

open Filter Topology Metric

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {A : Operator k} {U : JointPoint k → ℝ}
  {D : Set (JointPoint k)} {x a b : JointPoint k} {r : ℝ}

theorem joint_segment_ball (ha : a ∈ ball x (r/6)) (hb : b ∈ ball x (r/6))
    {s : ℂ} (hs : ‖s‖ < 2) : a + s • (b-a) ∈ ball x r := by
  rw [mem_ball] at ha hb ⊢
  refine lt_of_le_of_lt (dist_triangle _ a _) ?_
  rw [dist_eq_norm (a + s • (b-a)), add_sub_cancel_left, norm_smul, ← dist_eq_norm]
  have h₁ := mul_le_mul_of_nonneg_right hs.le (dist_nonneg (x := b) (y := a))
  have h₂ := dist_triangle_right b a x
  linarith [dist_nonneg (x := a) (y := x)]

/-- Real analyticity along complex affine lines through points of D. -/
def analyticAlongLines (U : JointPoint k → ℝ) (D : Set (JointPoint k)) : Prop :=
  ∀ x ∈ D, ∀ a b : JointPoint k, ∀ z : ℂ, x = a + z • b →
    AnalyticAt ℝ (fun s : ℂ ↦ U (a + s • b)) z

theorem analyticAlongLines.mono {E : Set (JointPoint k)}
    (hU : analyticAlongLines U D) (hE : E ⊆ D) : analyticAlongLines U E :=
  fun x hx ↦ hU x (hE hx)

theorem joint_propagation_ball (hU : analyticAlongLines U (ball x r))
    (hne : ∀ᶠ n in atTop, ∀ y ∈ ball x r, jointDet A n y ≠ 0)
    (ha : a ∈ ball x (r/6)) (hb : b ∈ ball x (r/6))
    (hl : ∀ᶠ w in 𝓝 a, Tendsto (fun i ↦ normalizedDet A i w) atTop (𝓝 (U w))) :
    Tendsto (fun i ↦ normalizedDet A i b) atTop (𝓝 (U b)) := by
  have hne' : ∀ᶠ i in atTop, ∀ s : ℂ, ‖s‖ < 2 → jointDet A i (a + s • (b-a)) ≠ 0 := by
    filter_upwards [hne] with n hn
    exact fun s hs ↦ hn _ (joint_segment_ball ha hb hs)
  have hu : AnalyticOnNhd ℝ (fun s : ℂ ↦ U (a+s • (b-a))) (ball 0 2) := by
    intro s hs
    rw [mem_ball, dist_zero_right] at hs
    exact hU _ (joint_segment_ball ha hb hs) a (b-a) s rfl
  simpa only [one_smul, add_sub_cancel] using
    continue_normalizedDet A a (b-a) (by norm_num : (0:ℝ) < 2) hne' hu hl 1 (by norm_num)

theorem propagate_determinant (hD : IsOpen D) (hU : analyticAlongLines U D)
    (hne : ∀ x ∈ D, ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ ball x r, jointDet A n y ≠ 0)
    (hx : x ∈ D)
    (hc : x ∈ closure (interior
      {w | Tendsto (fun i ↦ normalizedDet A i w) atTop (𝓝 (U w))})) :
    x ∈ interior {w | Tendsto (fun i ↦ normalizedDet A i w) atTop (𝓝 (U w))} := by
  obtain ⟨r,hr,hn⟩ := hne x hx
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds hx)
  have hp : 0 < min r s / 6 := by positivity
  obtain ⟨a,ha,hd⟩ := Metric.mem_closure_iff.mp hc _ hp
  rw [mem_interior_iff_mem_nhds] at ha ⊢
  refine mem_of_superset (ball_mem_nhds x hp) fun b hb ↦ ?_
  refine joint_propagation_ball (hU.mono ?_) ?_ ?_ hb ha
  · exact (ball_subset_ball (min_le_right r s)).trans hsub
  · filter_upwards [hn] with n hn'
    exact fun y hy ↦ hn' _ (ball_subset_ball (min_le_left r s) hy)
  · rwa [mem_ball, dist_comm]

theorem tendsto_joint_determinant (hD : IsOpen D) (hc : IsPreconnected D)
    (hU : analyticAlongLines U D)
    (hne : ∀ x ∈ D, ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ ball x r, jointDet A n y ≠ 0)
    (hpatch : ∃ x ∈ D, ∀ᶠ y in 𝓝 x, Tendsto
      (fun i ↦ normalizedDet A i y) atTop (𝓝 (U y))) :
    ∀ x ∈ D, Tendsto (fun i ↦ normalizedDet A i x) atTop (𝓝 (U x)) := by
  let L := {w | Tendsto (fun i ↦ normalizedDet A i w) atTop (𝓝 (U w))}
  obtain ⟨a,ha,hla⟩ := hpatch
  have hin : D ⊆ interior L := hc.subset_of_closure_inter_subset isOpen_interior
    ⟨a,ha,mem_interior_iff_mem_nhds.mpr hla⟩
    (fun _ hx ↦ propagate_determinant hD hU hne hx.2 hx.1)
  exact fun _ hx ↦ interior_subset (hin hx)

end HeunSpectralTrees.Selection
