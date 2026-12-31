module
public import HeunSpectralTrees.LowContact.OpenSides
import Mathlib.Tactic.Linarith

/-! # A compact edge in a varying contour -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology


variable {f : ℂ → ℂ} {T : ℂ}

theorem vanishing_edge {ι : Type*} {L : Filter ι} {p q : ι → ℂ}
    (h : Tendsto (fun u : ι × ℝ => (q u.1-p u.1)*f (side (p u.1) (q u.1) u.2))
      (L ×ˢ 𝓟 time) (𝓝 0)) :
    Tendsto (fun i => edge f (p i) (q i)) L (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := h.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  rw [eventually_prod_principal_iff] at he
  filter_upwards [he] with i hi
  rw [dist_zero_right]
  have hb (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      ‖(q i-p i)*f (side (p i) (q i) t)‖ ≤ ε/2 :=
    by simpa only [dist_zero_right] using (Metric.mem_ball.mp (hi _ (Ioo_subset_Icc_self ht))).le
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  simpa [edge,pieceMeasure] using norm_setIntegral_le_of_norm_le_const (μ := volume)
    (show volume (Ioo (0:ℝ) 1) < ⊤ by simp) hb

def distant (T : ℂ) := comap Complex.re atTop ⊓ 𝓟 (faces T)

theorem end_zero (h : T.im ≠ 0) (hf : Tendsto f (distant T) (𝓝 0)) :
    Tendsto (fun R : ℝ => edge f R (T+R)) atTop (𝓝 0) := by
  have he : Tendsto (fun v : ℝ × ℝ => grid T v.1 v.2) (atTop ×ˢ 𝓟 time) (distant T) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (tendsto_atTop.mpr ?_), tendsto_principal.mpr ?_⟩
    · intro M
      rw [eventually_prod_principal_iff]
      filter_upwards [eventually_ge_atTop (M+|T.re|)] with R hR t ht
      change M ≤ (grid T R t).re
      simp [grid]
      nlinarith [ht.1,ht.2,neg_abs_le T.re,abs_nonneg T.re]
    rw [eventually_prod_principal_iff]
    filter_upwards [eventually_gt_atTop 0] with R hR t ht
    exact faces_grid h hR.le ht (add_pos_of_pos_of_nonneg hR ht.1)
  apply vanishing_edge (p := fun R : ℝ => R) (q := fun R => T+R)
  simpa only [Function.comp_def,side_end,add_sub_cancel_right,mul_zero] using
    (hf.comp he).const_mul T

end HeunSpectralTrees.LowContact.Hull
