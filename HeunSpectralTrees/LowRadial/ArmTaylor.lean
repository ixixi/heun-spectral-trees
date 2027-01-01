module

public import HeunSpectralTrees.LowRadial.Bending
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-! # Testing a linear relation of arm integrals against holomorphic functions -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory Metric
open scoped NNReal
noncomputable section

variable {k : ℕ} {G : ℂ → ℂ}

theorem Arm.integrable_eval (a : Arm) (h : Continuous G) :
    IntegrableOn (fun s => a.weight s * G (a.curve s)) (Ioo 0 1) :=
  a.integrable.mul_continuousOn_of_subset (h.comp_continuousOn a.continuous)
    measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self

theorem Arm.eval_partialSum (a : Arm) (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    a.eval (p.partialSum n) = ∑ m ∈ Finset.range n, a.moment m * p.coeff m := by
  simp only [Arm.eval,FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,Finset.mul_sum,← mul_assoc]
  rw [integral_finsetSum]
  · simp only [Arm.moment,Arm.eval,integral_mul_const]
  intro m _
  exact (a.integrable_eval (G := fun z => z^m) (by fun_prop)).mul_const _

theorem Arm.eval_uniform (a : Arm) {r : ℝ} (h : MapsTo a.curve (Icc 0 1) (ball 0 r))
    {p : ℕ → ℂ → ℂ} (hp : ∀ n, Continuous (p n))
    (hc : ContinuousOn G (ball 0 r)) (hu : TendstoUniformlyOn p G atTop (ball 0 r)) :
    Tendsto (fun n => a.eval (p n)) atTop (𝓝 (a.eval G)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.comp a.continuous h)
  have hs := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
  apply tendsto_integral_filter_of_dominated_convergence (fun s => ‖a.weight s‖*(C+1))
  · exact Eventually.of_forall fun n => (a.integrable_eval (hp n)).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with n hn
    filter_upwards [hs] with s hs'
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have he := hn (a.curve s) (h (Ioo_subset_Icc_self hs'))
    rw [dist_comm,dist_eq_norm] at he
    have he' := hC s (Ioo_subset_Icc_self hs')
    simp only [Function.comp_apply] at he'
    linarith [norm_sub_norm_le (p n (a.curve s)) (G (a.curve s))]
  · exact a.integrable.norm.mul_const _
  · filter_upwards [hs] with s hs'
    exact tendsto_const_nhds.mul (hu.tendsto_at (h (Ioo_subset_Icc_self hs')))

def Vanishes (A : Fin (k+1) → Arm) (L : (Fin (k+1) → ℂ) →L[ℂ] ℂ) :=
  ∀ n, L (fun j => (A j).moment n) = 0

theorem holomorphic_tests {A : Fin (k+1) → Arm} {L : (Fin (k+1) → ℂ) →L[ℂ] ℂ}
    (hL : Vanishes A L) {r R : ℝ≥0} (hr : r < R)
    (h : ∀ j, MapsTo (A j).curve (Icc 0 1) (ball 0 r))
    (hd : DifferentiableOn ℂ G (closedBall 0 R)) :
    L (fun j => (A j).eval G) = 0 := by
  let p := cauchyPowerSeries G 0 R
  have ht : TendstoUniformlyOn p.partialSum G atTop (ball 0 r) := by
    simpa only [zero_add] using
      (hd.hasFPowerSeriesOnBall (lt_of_le_of_lt (by exact bot_le) hr)).tendstoUniformlyOn
        (ENNReal.coe_lt_coe.mpr hr)
  have hc := hd.continuousOn.mono
    ((ball_subset_ball (show (r:ℝ) ≤ R from hr.le)).trans ball_subset_closedBall)
  have he : Tendsto (fun n j => (A j).eval (p.partialSum n)) atTop
      (𝓝 (fun j => (A j).eval G)) :=
    tendsto_pi_nhds.mpr fun j => (A j).eval_uniform (h j) p.partialSum_continuous hc ht
  refine tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp he) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  change (0:ℂ) = L (fun j => (A j).eval (p.partialSum n))
  rw [show (fun j => (A j).eval (p.partialSum n)) =
      ∑ m ∈ Finset.range n, p.coeff m • (fun j => (A j).moment m) by
    ext j
    simp [Finset.sum_apply,Arm.eval_partialSum,mul_comm]]
  unfold Vanishes at hL
  simp [map_sum,hL]

end
end HeunSpectralTrees.LowRadial
