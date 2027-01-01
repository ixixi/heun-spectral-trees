module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Generating function for paired modes

The two frequencies −(n+1) and n+2 have the same inverse quadratic
weight. Summing with those weights gives a continuous function on
the closed unit disk. Only on its interior is a logarithmic Taylor
series used.
-/

namespace HeunSpectralTrees.Spatial

open Filter Set Topology

noncomputable section

def coeff (n : ℕ) : ℝ := 1/(((n:ℝ)+1)*((n:ℝ)+2))

theorem coeff_pos (n : ℕ) : 0 < coeff n := by unfold coeff; positivity

theorem coeff_sum : HasSum coeff 1 := by
  have h (n : ℕ) : ∑ i ∈ Finset.range n, coeff i = 1 - 1/((n:ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,Nat.cast_succ]
      unfold coeff
      field_simp
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => (coeff_pos n).le)]
  simp only [h]
  have h₁ : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_const_nhds.div_atTop (a := (1:ℝ)) h₁))

def gen (z : ℂ) := ∑' n : ℕ, (coeff n:ℂ)*z^(n+1)

theorem gen_major (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(coeff n:ℂ)*z^(n+1)‖ ≤ coeff n := by
  rw [norm_mul,Complex.norm_real, Real.norm_of_nonneg (coeff_pos n).le,norm_pow]
  exact mul_le_of_le_one_right (coeff_pos n).le (pow_le_one₀ (norm_nonneg _) hz)

theorem gen_sum {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ => (coeff n:ℂ)*z^(n+1)) (gen z) :=
  (coeff_sum.summable.of_norm_bounded (fun n => gen_major n hz)).hasSum

theorem gen_inner {z : ℂ} (hz : ‖z‖ < 1) :
    z * gen z = z + (1-z)*Complex.log (1-z) := by
  have h := Complex.hasSum_taylorSeries_neg_log' hz
  have hh := (hasSum_nat_add_iff' 1).mpr h
  have he := (h.mul_left z).sub hh
  have he' : HasSum (fun n : ℕ => z*((coeff n:ℂ)*z^(n+1)))
      (z + (1-z)*Complex.log (1-z)) := by
    convert he using 1
    · funext n
      unfold coeff
      simp only [Nat.cast_add,Nat.cast_one,Complex.ofReal_div,Complex.ofReal_add,
        Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_ofNat]
      have h₁ : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h₂ : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (by omega : n+2 ≠ 0)
      rw [show (n:ℂ)+1+1 = n+2 by ring,pow_succ _ (n+1)]
      field_simp
      ring
    · simp
      ring
  exact ((gen_sum hz.le).mul_left z).unique he'

theorem gen_closed {z : ℂ} (hz : ‖z‖ = 1) (hp : 1-z ∈ Complex.slitPlane) :
    z * gen z = z + (1-z)*Complex.log (1-z) := by
  have hs : ContinuousOn gen (Metric.closedBall 0 1) := by
    refine continuousOn_tsum (fun _ => by fun_prop) coeff_sum.summable ?_
    exact fun n w h => gen_major n (by simpa using h)
  have hc : ContinuousAt (fun w : ℂ => w + (1-w)*Complex.log (1-w)) z := by
    exact continuousAt_id.add ((continuousAt_const.sub continuousAt_id).mul
      ((continuousAt_clog hp).comp (continuousAt_const.sub continuousAt_id)))
  have hm : z ∈ closure (Metric.ball (0:ℂ) 1) := by
    rw [closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]
    simpa using hz.le
  have hn := mem_closure_iff_nhdsWithin_neBot.mp hm
  have hl : ContinuousWithinAt (fun w => w * gen w) (Metric.ball 0 1) z :=
    continuousWithinAt_id.mul ((hs _
      (by simpa using hz.le)).mono Metric.ball_subset_closedBall)
  have he : (fun w => w * gen w) =ᶠ[𝓝[Metric.ball 0 1] z]
      (fun w => w + (1-w)*Complex.log (1-w)) :=
    eventually_mem_nhdsWithin.mono fun _ h => gen_inner (by simpa using h)
  exact tendsto_nhds_unique hl (hc.continuousWithinAt.tendsto.congr' he.symm)

end
end HeunSpectralTrees.Spatial
