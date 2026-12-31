module

public import HeunSpectralTrees.Selection.Propagation
public import HeunSpectralTrees.Selection.Discriminant
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith

/-!
# Local uniformity in the joint parameter space
-/

@[expose] public noncomputable section

open Filter Topology Metric

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {A : Operator k} {U : JointPoint k → ℝ}
  {D : Set (JointPoint k)} {x : JointPoint k} {r : ℝ}

theorem joint_equi (hr : 0 < r)
    (hne : ∀ᶠ n in atTop, ∀ y ∈ ball x r, jointDet A n y ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ y ∈ ball x δ,
      dist (normalizedDet A n x) (normalizedDet A n y) < ε := by
  let b := 2 + 2/ε
  have hb : 2 < b := lt_add_of_pos_right _ (by positivity)
  have hb₀ : 0 < b := lt_trans (by norm_num) hb
  refine ⟨r/b, div_pos hr hb₀, ?_⟩
  filter_upwards [hne] with n hn
  intro y hy
  have hne' (w : ℂ) (hw : ‖w‖ < b) : jointDet A n (x + w • (y-x)) ≠ 0 := by
    apply hn
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm]
    rw [mem_ball, lt_div_iff₀ hb₀, mul_comm] at hy
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hw.le dist_nonneg) hy
  have ht := line_estimate A n x (y-x) (z := 1) hb₀ hne' (by rw [norm_one]; linarith)
  rw [dist_comm,Real.dist_eq]
  rw [one_smul, add_sub_cancel, norm_one] at ht
  apply ht.trans_lt
  rw [div_lt_iff₀ (half_pos hb₀)]
  have h : 2/ε < b := lt_add_of_pos_left _ (by norm_num)
  rw [div_lt_iff₀ hε] at h
  linarith

theorem locally_uniform_determinant (hD : IsOpen D)
    (hc : IsPreconnected {x ∈ D | (monicPolynomial x.1).Separable})
    (hs : IsOpen {x : JointPoint k | (monicPolynomial x.1).Separable})
    (huc : ∀ x ∈ D, ContinuousAt U x)
    (hU : ∀ x ∈ D, (monicPolynomial x.1).Separable →
      ∀ a b : JointPoint k, ∀ z : ℂ, x = a + z • b →
        AnalyticAt ℝ (fun s : ℂ ↦ U (a + s • b)) z)
    (hne : ∀ x ∈ D, ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ ball x r, jointDet A n y ≠ 0)
    (hpatch : ∃ x ∈ D, ∀ᶠ y in 𝓝 x, Tendsto
      (fun i ↦ normalizedDet A i y) atTop (𝓝 (U y))) :
    TendstoLocallyUniformlyOn (normalizedDet A) U atTop D := by
  let S := {x ∈ D | (monicPolynomial x.1).Separable}
  have hS : IsOpen S := hD.inter hs
  have hp : ∃ x ∈ S, ∀ᶠ y in 𝓝 x, Tendsto
      (fun i ↦ normalizedDet A i y) atTop (𝓝 (U y)) := by
    obtain ⟨a,ha,ha'⟩ := hpatch
    have h := mem_closure_iff_nhds.mp (separable_dense_open hD ha)
    obtain ⟨b,hb,hb'⟩ := h _ (eventually_eventually_nhds.mpr ha')
    exact ⟨b,hb',hb⟩
  have ht := tendsto_joint_determinant hS hc
    (U := U) (fun x hx ↦ hU x hx.1 hx.2) (fun x hx ↦ hne x hx.1) hp
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx ↦ ?_
  have h5 : 0 < ε/5 := by positivity
  obtain ⟨r,hr,hn⟩ := hne x hx
  obtain ⟨δ,hδ,he⟩ := joint_equi hr hn h5
  have hu := (huc x hx).preimage_mem_nhds (ball_mem_nhds (U x) h5)
  have hK := inter_mem (ball_mem_nhds _ hδ) hu
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff_nhds.mp (separable_dense_open hD hx) _ hK
  have hwU := mem_ball.mp (show U w ∈ ball (U x) (ε/5) from hw.2)
  refine ⟨ball x δ ∩ U ⁻¹' (ball (U x) (ε/5)),mem_nhdsWithin_of_mem_nhds hK,?_⟩
  filter_upwards [he,(ht w hw').eventually (ball_mem_nhds _ h5)] with n hen htn
  intro y hy
  have hy' := mem_ball.mp (show U y ∈ ball (U x) (ε/5) from hy.2)
  have hnw := mem_ball.mp htn
  have h₁ := dist_triangle_right (U y) (U w) (U x)
  have h₂ := dist_triangle_right (U y) (normalizedDet A n w) (U w)
  have h₃ := dist_triangle_left (normalizedDet A n w) (normalizedDet A n y) (normalizedDet A n x)
  have h₄ := dist_triangle (U y) (normalizedDet A n w) (normalizedDet A n y)
  linarith [hen y hy.1,hen w hw.1]

end HeunSpectralTrees.Selection
