module

public import HeunSpectralTrees.Finite.HighSpeed
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! # Arclength along a strip and the inverse log-arclength map -/

namespace HeunSpectralTrees.Finite.High.Strip

open Real Filter Topology MeasureTheory Set

noncomputable section

variable {k : ℕ} {r : ℝ}

def arclength (k : ℕ) (r t : ℝ) := ∫ z in Iic t, speed k r z

theorem speed_integrable (k : ℕ) (hr : 0 < r) (t : ℝ) :
    IntegrableOn (speed k r) (Iic t) := by
  refine ((integrableOn_exp_Iic t).const_mul r).mono' (speed_cont k r).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (speed_pos k hr z).le]
  exact speed_le_exp k hr z

theorem arclength_bot (k : ℕ) (r : ℝ) : Tendsto (arclength k r) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

theorem darclength (k : ℕ) (hr : 0 < r) (t : ℝ) :
    HasDerivAt (arclength k r) (speed k r t) t := by
  have he : arclength k r = fun u => (∫ v in (0:ℝ)..u, speed k r v)+arclength k r 0 := by
    funext u
    exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
      (speed_integrable k hr 0) (speed_integrable k hr u))
  rw [he]
  have hc := speed_cont k r
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem speed_le_length (hk : 0 < k) (hr : 0 < r) (t : ℝ) :
    speed k r t ≤ arclength k r t := by
  have hd := fun y => (darclength k hr y).fun_sub (speed_derivative hk hr y)
  have h := monotone_of_hasDerivAt_nonneg hd (by
    intro y
    have hp := speed_pos k hr y
    apply sub_nonneg.mpr
    exact mul_le_of_le_one_right hp.le (sub_le_self _ (by positivity)))
  have ht : Tendsto (fun y => arclength k r y-speed k r y) atBot (𝓝 0) := by
    simpa using (arclength_bot k r).sub (speed_bot k hr)
  exact sub_nonneg.mp (le_of_tendsto ht ((eventually_le_atBot t).mono fun _ h' => h h'))

theorem arclength_pos (hk : 0 < k) (hr : 0 < r) (t : ℝ) : 0 < arclength k r t :=
  (speed_pos k hr t).trans_le (speed_le_length hk hr t)

theorem arclength_top (hk : 0 < k) (hr : 0 < r) : Tendsto (arclength k r) atTop atTop := by
  have hi : StrictMono (speed k r) := by
    refine strictMono_of_hasDerivAt_pos (speed_derivative hk hr) fun y => ?_
    exact mul_pos (speed_pos k hr _) (sub_pos.mpr (pow_lt_one₀
      (div_pos (speed_pos k hr _) hr).le ((div_lt_one hr).mpr (speed_lt hk hr _)) hk.ne'))
  have hd := fun y => (darclength k hr y).fun_sub
    ((hasDerivAt_id' y).const_mul (speed k r 0))
  have hc : Continuous (fun y => arclength k r y-speed k r 0*y) :=
    continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun y => speed k r y-speed k r 0*1) (convex_Ici 0) hc.continuousOn
    (fun y _ => (hd y).hasDerivWithinAt) (by
      intro y hy
      rw [interior_Ici] at hy
      rw [mul_one]
      exact sub_nonneg.mpr (hi hy).le)
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_id.const_mul_atTop (speed_pos k hr 0))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
  have h := hm self_mem_Ici hy hy
  change speed k r 0*y ≤ _
  linarith only [h,arclength_pos hk hr 0]

def logLength (k : ℕ) (r t : ℝ) := log (arclength k r t)

theorem dlogLength (hk : 0 < k) (hr : 0 < r) (t : ℝ) :
    HasDerivAt (logLength k r) (speed k r t/arclength k r t) t :=
  (darclength k hr t).log (arclength_pos hk hr t).ne'

def stripMap (hk : 0 < k) (hr : 0 < r) : ℝ ≃o ℝ :=
  let hd := dlogLength hk hr
  let hc : Continuous (logLength k r) :=
    continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  let ht : Tendsto (logLength k r) atTop atTop := tendsto_log_atTop.comp (arclength_top hk hr)
  let hb : Tendsto (logLength k r) atBot atBot :=
    tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨arclength_bot k r,
      Eventually.of_forall fun t => arclength_pos hk hr t⟩)
  StrictMono.orderIsoOfSurjective _ (strictMono_of_hasDerivAt_pos hd fun y =>
    div_pos (speed_pos k hr y) (arclength_pos hk hr y)) (hc.surjective ht hb)

end
end HeunSpectralTrees.Finite.High.Strip
