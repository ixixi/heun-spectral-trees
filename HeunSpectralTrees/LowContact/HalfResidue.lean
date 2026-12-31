module
public import HeunSpectralTrees.LowContact.PoleRim
public import HeunSpectralTrees.LowContact.PoleEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # The pole formula in a half-sector -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology


variable {T a : ℂ} {R : ℝ} {A : ℂ → ℂ}

structure Chart (T : ℂ) (A : ℂ → ℂ) : Prop where
  regular : DifferentiableOn ℂ A (W T)
  closed : ContinuousOn A (closure (W T))
  separate : ∀ a ∈ W T, ∀ z ∈ closure (W T), z ≠ a → A z ≠ A a
  derivative : ∀ a ∈ W T, deriv A a ≠ 0
  far : ∀ M : ℝ, ∀ᶠ R : ℝ in atTop, ∀ t ∈ time, M < ‖A (grid T R t)‖

theorem chart_residue (hc : Chart T A) (h : T.im ≠ 0) (ha : a ∈ W T) (hr : pos T a < R) :
    rim (pull A (A a)) T R = (-(deriv A a)⁻¹)*(orientation T*(2*π*Complex.I)) := by
  obtain ⟨he,hd⟩ := extension ((open_W T).mem_nhds ha)
    hc.closed hc.regular (hc.derivative _ ha) (hc.separate _ ha)
  have hr' : 0 ≤ R := (ha.2.2.trans hr).le
  have h₀ (t : ℝ) (ht : t ∈ time) :
      side 0 R t ∈ closure (W T) ∧ side 0 R t ≠ a := by
    rw [side_ground T]
    exact ⟨grid_closed h (mul_nonneg ht.1 hr') (left_mem_Icc.mpr zero_le_one),
      fun e => ha.1.ne' (e ▸ (grid_coord h (t*R) 0).1)⟩
  have h₁ (t : ℝ) (ht : t ∈ time) :
      side R (T+R) t ∈ closure (W T) ∧ side R (T+R) t ≠ a := by
    rw [side_end]
    exact ⟨grid_closed h hr' ht,fun e => hr.ne (e ▸ (grid_coord h R t).2)⟩
  have h₂ (t : ℝ) (ht : t ∈ time) :
      side T (T+R) t ∈ closure (W T) ∧ side T (T+R) t ≠ a := by
    rw [side_roof]
    exact ⟨grid_closed h (mul_nonneg ht.1 hr') (right_mem_Icc.mpr zero_le_one),
      fun e => ha.2.1.ne (e ▸ (grid_coord h (t*R) 1).1)⟩
  have h₃ (t : ℝ) (ht : t ∈ time) :
      side 0 T t ∈ closure (W T) ∧ side 0 T t ≠ a := by
    rw [side_axis]
    exact ⟨grid_closed h le_rfl ht,fun e => ha.2.2.ne' (e ▸ (grid_coord h 0 t).2)⟩
  rw [← rim_kernel h ha hr, rim,pole_edge he (fun _ ht => (h₀ _ ht).1) (fun _ ht => (h₀ _ ht).2),
    pole_edge he (fun _ ht => (h₁ _ ht).1) (fun _ ht => (h₁ _ ht).2),
    pole_edge he (fun _ ht => (h₂ _ ht).1) (fun _ ht => (h₂ _ ht).2),
    pole_edge he (fun _ ht => (h₃ _ ht).1) (fun _ ht => (h₃ _ ht).2)]
  have hh := rim_regular h hr' he hd
  unfold rim at hh ⊢
  linear_combination -hh

theorem chart_away (hc : Chart T A) (h : T.im ≠ 0) (hr : 0 ≤ R)
    {z : ℂ} (hz : ∀ w ∈ closure (W T), A w ≠ z) :
    rim (pull A z) T R = 0 := by
  exact rim_regular h hr
    ((continuousOn_const.sub hc.closed).inv₀ fun w hw => sub_ne_zero.mpr (hz _ hw).symm)
    (((differentiable_const z).differentiableOn.sub hc.regular).inv fun w hw =>
      sub_ne_zero.mpr (hz _ (subset_closure hw)).symm)

theorem chart_end (hc : Chart T A) (z : ℂ) :
    Tendsto (fun R : ℝ => edge (pull A z) R (T+R)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hi : Tendsto (fun u : ℝ => ‖T‖*u⁻¹) atTop (𝓝 0) := by
    simpa using (show Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero).const_mul ‖T‖
  obtain ⟨M,hM,hε'⟩ := ((eventually_gt_atTop 0).and (hi.eventually (gt_mem_nhds hε))).exists
  filter_upwards [hc.far (M+‖z‖)] with R hR
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ hε'
  have hb (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      ‖(T+R-R)*pull A z (side R (T+R) t)‖ ≤ ‖T‖*M⁻¹ := by
    rw [add_sub_cancel_right,side_end,pull,norm_mul,norm_inv]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← one_div,← one_div M]
    apply one_div_le_one_div_of_le hM
    rw [norm_sub_rev]
    linarith [hR t (Ioo_subset_Icc_self ht),norm_sub_norm_le (A (grid T R t)) z]
  simpa [edge,pieceMeasure] using norm_setIntegral_le_of_norm_le_const (μ := volume)
    (show volume (Ioo (0:ℝ) 1) < ⊤ by simp) hb

end HeunSpectralTrees.LowContact.Hull
