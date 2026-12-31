module

public import HeunSpectralTrees.Periods.PeriodCharts
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Tactic.Ring

/-! # Local exactness for an ordinary lifted arc, uniformly in the parameter -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {z y : ℝ → ℂ} {x : ℝ}

structure OrdinaryArc (k : ℕ) (Q : ℂ[X]) (t : ℂ) (z y : ℝ → ℂ) : Prop where
  regular : ∀ x ∈ Icc (0:ℝ) 1, (t,z x,y x) ∈ regularTriples k Q
  diff : ∀ x ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ z x
  smooth : ContinuousOn (deriv z) (Icc 0 1)
  lift : ∀ x ∈ Icc (0:ℝ) 1, ContinuousAt y x

theorem OrdinaryArc.continuous (h : OrdinaryArc k Q t z y) :
    ContinuousOn z (Icc 0 1) ∧ ContinuousOn y (Icc 0 1) :=
  ⟨fun x hx => (h.diff x hx).continuousAt.continuousWithinAt,
   fun x hx => (h.lift x hx).continuousWithinAt⟩

theorem OrdinaryArc.shift (h : OrdinaryArc k Q t z y) (hk : 2 ≤ k) :
    ∀ᶠ s in 𝓝 t, (∀ x ∈ Icc (0:ℝ) 1, (s,z x,shiftedLift k t s z y x) ∈ regularTriples k Q) ∧
    ContinuousOn (pathDensity s z (shiftedLift k t s z y)) (Icc 0 1) ∧
    etaGerm k t z y s = ∫ x in (0:ℝ)..1, pathDensity s z (shiftedLift k t s z y) x := by
  have hn (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : z x - t ≠ 0 := (h.regular x hx).1
  obtain ⟨hz,hy⟩ := h.continuous
  have hu : ContinuousOn (invGap t z) (Icc 0 1) :=
    (hz.sub continuousOn_const).inv₀ hn
  obtain ⟨r,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hR : 0 < max 1 r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖invGap t z x‖ ≤ max 1 r :=
    (hr x hx).trans (le_max_right _ _)
  filter_upwards [ball_mem_nhds t (by positivity : 0 < 1/(2*max 1 r))] with s hs
  have hshift (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : shiftFactor t s z x ∈ Complex.slitPlane :=
    transport_slit hR (ball_subset_closedBall hs) (hb x hx)
  have hn' (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : z x-s ≠ 0 := by
    rw [shift_gap s (hn x hx)]
    exact mul_ne_zero (hn x hx) (Complex.slitPlane_ne_zero (hshift x hx))
  have hy' : ContinuousOn (shiftedLift k t s z y) (Icc 0 1) := hy.mul
    ((continuousOn_const.sub (continuousOn_const.mul hu)).cpow continuousOn_const hshift)
  refine ⟨fun x hx => ⟨hn' x hx,shifted_cover s hk (hn x hx) (h.regular x hx).2⟩,
    (hy'.div (hz.sub continuousOn_const) hn').mul h.smooth,?_⟩
  rw [eta_integral k hR (fun _ hx => hb _ (Ioo_subset_Icc_self hx))
    (fun _ hx => hn _ (Ioo_subset_Icc_self hx)) hs,
    intervalIntegral.integral_of_le zero_le_one,← restrict_Ioo_eq_restrict_Ioc]
  rfl

def arcIntegral (k : ℕ) (t : ℂ) (z y : ℝ → ℂ) (x : ℝ) (s : ℂ) :=
  ∫ u in (0:ℝ)..x, pathDensity s z (shiftedLift k t s z y) u

theorem OrdinaryArc.trace (h : OrdinaryArc k Q t z y) (hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun a : ℂ × ℝ => (a.1,z a.2,shiftedLift k t a.1 z y a.2)) (𝓝 (t,x))
      (𝓝 (t,z x,y x)) := by
  have hz : ContinuousAt (fun a : ℂ × ℝ => z a.2) (t,x) :=
    (h.diff x hx).continuousAt.comp continuous_snd.continuousAt
  have hy : ContinuousAt (fun a : ℂ × ℝ => y a.2) (t,x) :=
    (h.lift x hx).comp continuous_snd.continuousAt
  have ht : ContinuousAt (fun a : ℂ × ℝ => a.1) (t,x) := continuous_fst.continuousAt
  have hc : ContinuousAt (fun a : ℂ × ℝ => shiftedLift k t a.1 z y a.2) (t,x) :=
    hy.mul ((continuousAt_const.sub ((ht.sub continuousAt_const).mul
      ((hz.sub continuousAt_const).inv₀ (h.regular x hx).1))).cpow continuousAt_const
        (by simp [Complex.one_mem_slitPlane]))
  simpa only [shiftedLift,shiftFactor,sub_self,zero_mul,sub_zero,Complex.one_cpow,mul_one] using
    ht.tendsto.prodMk_nhds (hz.tendsto.prodMk_nhds hc.tendsto)

end HeunSpectralTrees.Periods
