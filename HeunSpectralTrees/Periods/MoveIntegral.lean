module

public import HeunSpectralTrees.Periods.Action
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-! # Integrals on a fixed compact parameter interval -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {t s : ℂ} {r : ℝ} {F G : ℂ → ℝ → ℂ}

theorem action_diff_integral
    (hf : ContinuousOn (Function.uncurry F) (closedBall t r ×ˢ Icc (0:ℝ) 1))
    (hg : ContinuousOn (Function.uncurry G) (closedBall t r ×ˢ Icc (0:ℝ) 1))
    (hd : ∀ u ∈ closedBall t r, ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt (fun y => F y x) (G u x) u)
    (hs : s ∈ ball t r) :
    HasDerivAt (fun y => ∫ x, F y x ∂pathMeasure) (∫ x, G s x ∂pathMeasure) s := by
  obtain ⟨L,hL⟩ := ((isCompact_closedBall t r).prod isCompact_Icc).exists_bound_of_continuousOn hg
  have hb : closedBall t r ∈ 𝓝 s := mem_of_superset (isOpen_ball.mem_nhds hs) ball_subset_closedBall
  have hi (A : ℂ → ℝ → ℂ)
      (ha : ContinuousOn (Function.uncurry A) (closedBall t r ×ˢ Icc (0:ℝ) 1))
      (u : ℂ) (hu : u ∈ closedBall t r) : Integrable (A u) pathMeasure := by
    have hc : ContinuousOn (A u) (Icc (0:ℝ) 1) :=
      ha.comp (f := fun x => (u,x)) (by fun_prop) fun x hx => ⟨hu,hx⟩
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have ht : Ioo (0:ℝ) 1 ∈ ae pathMeasure := ae_restrict_mem measurableSet_Ioo
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => L) hb ?_ (hi F hf _ (ball_subset_closedBall hs))
    (hi G hg _ (ball_subset_closedBall hs)).aestronglyMeasurable ?_ ?_ ?_).2
  · filter_upwards [hb] with u hu
    exact (hi F hf _ hu).aestronglyMeasurable
  · filter_upwards [ht] with x hx
    exact fun u hu => hL (u,x) ⟨hu,Ioo_subset_Icc_self hx⟩
  · unfold pathMeasure
    exact ((continuousOn_const (c := L)).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  · filter_upwards [ht] with x hx
    exact fun u hu => hd _ hu _ (Ioo_subset_Icc_self hx)

theorem action_boundary_zero {A B H : ℝ → ℂ}
    (hA : ContinuousOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1))
    (hD : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt H (A x+B x) x)
    (hz : H 0 = H 1) :
    (∫ x, A x ∂pathMeasure) = -(∫ x, B x ∂pathMeasure) := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := H) (a := 0) (b := 1) (f' := fun x => A x + B x)
    (by rw [uIcc_of_le zero_le_one]; exact hD)
    (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le zero_le_one]; exact hA.add hB)
  rw [intervalIntegral.integral_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc,
    integral_add ((hA.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      ((hB.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self),hz,sub_self] at hi
  exact eq_neg_of_add_eq_zero_left hi

end HeunSpectralTrees.Periods
