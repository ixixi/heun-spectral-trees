module

public import HeunSpectralTrees.Geometry.PolarEnd
public import HeunSpectralTrees.Geometry.InnerArguments
public import HeunSpectralTrees.Geometry.RaySum
public import HeunSpectralTrees.Geometry.RayValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithms determined by a chosen central angle -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open Real
variable {z : ℂ} {θ α : ℝ} {ι : Type*} {l : Filter ι} {u : ι → ℂ}

def rayLog (θ : ℝ) (z : ℂ) : ℂ := Complex.log (z / phase θ) + (θ:ℂ)*Complex.I

def rayArg (θ : ℝ) (z : ℂ) : ℝ := (unitDirection z / phase θ).arg + θ

theorem exp_rayLog (θ : ℝ) (hz : z ≠ 0) : Complex.exp (rayLog θ z) = z := by
  rw [rayLog,Complex.exp_add,Complex.exp_log (div_ne_zero hz (phase_ne _))]
  exact div_mul_cancel₀ _ (phase_ne _)

theorem rayLog_regular (hz : z / phase θ ∈ Complex.slitPlane) :
    AnalyticAt ℂ (rayLog θ) z ∧ HasDerivAt (rayLog θ) z⁻¹ z := by
  have hd := ((Complex.hasDerivAt_log hz).comp (h := fun z : ℂ => z / phase θ)
    z ((hasDerivAt_id' z).div_const (phase θ))).add_const ((θ:ℂ)*Complex.I)
  refine ⟨((analyticAt_id.div analyticAt_const (phase_ne _)).clog hz).add analyticAt_const,?_⟩
  convert! hd using 1
  rw [inv_div,one_div,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (phase_ne _),one_mul]

theorem rayArg_limit (h : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase θ))) :
    Tendsto (fun i => rayArg θ (u i)) l (𝓝 θ) := by
  have h' := h.div_const (phase θ)
  rw [div_self (phase_ne _)] at h'
  simpa only [Complex.arg_one,zero_add] using!
    (((Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h').add_const θ)

theorem phase_rayArg (θ : ℝ) (hz : z ≠ 0) : phase (rayArg θ z) = unitDirection z := by
  have hn : unitDirection z ≠ 0 := by rw [← phase_arg hz]; exact phase_ne _
  have hu : ‖unitDirection z‖ = 1 := by rw [← phase_arg hz,phase_one]
  rw [rayArg,phase_add,phase_arg (div_ne_zero hn (phase_ne _)),unitDirection_quotient,
    show unitDirection (unitDirection z) = unitDirection z by
      change unitDirection z / (‖unitDirection z‖:ℂ) = _
      rw [hu,Complex.ofReal_one,div_one],
    show unitDirection (phase θ) = phase θ by rw [unitDirection,phase_one,Complex.ofReal_one,div_one],
    div_mul_cancel₀ _ (phase_ne _)]

theorem polar_rayArg (θ : ℝ) (hz : z ≠ 0) :
    (‖z‖:ℂ)*phase (rayArg θ z) = z := by
  rw [phase_rayArg θ hz,unitDirection,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr hz))]

theorem rayLog_polar {φ : ℝ} (hφ : φ-θ ∈ Ioo (-π) π) {r : ℝ} (hr : 0 < r) :
    rayLog θ ((r:ℂ)*phase φ) = (Real.log r:ℂ) + (φ:ℂ)*Complex.I ∧
      (r:ℂ)*phase φ / phase θ ∈ Complex.slitPlane := by
  have he : (r:ℂ)*phase φ / phase θ = (r:ℂ)*phase (φ-θ) := by rw [phase_sub,mul_div_assoc]
  have ha := log_polar hr hφ
  constructor
  · rw [rayLog,he,ha,Complex.ofReal_sub]
    ring
  · rw [he]
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_,norm_pos_iff.mp (by rwa [norm_polar hr])⟩
    have h := congrArg Complex.im ha
    simp only [Complex.log_im,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,
      Complex.ofReal_re,zero_add] at h
    exact h.trans_ne hφ.2.ne

theorem rayLog_limit (hn : ∀ᶠ i in l, u i ≠ 0)
    (h : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase θ))) :
    ∀ᶠ i in l, rayLog θ (u i) = (Real.log ‖u i‖:ℂ) + (rayArg θ (u i):ℂ)*Complex.I ∧
      u i / phase θ ∈ Complex.slitPlane := by
  have h' := (rayArg_limit h).sub_const θ
  rw [sub_self] at h'
  filter_upwards [hn,h'.eventually (Ioo_mem_nhds (neg_neg_of_pos pi_pos) pi_pos)] with i hi hh
  simpa only [polar_rayArg θ hi] using! rayLog_polar hh (norm_pos_iff.mpr hi)

theorem polar_exponential {r : ℝ} (hr : 0 < r) (α θ : ℝ) :
    Complex.exp ((α:ℂ)*((Real.log r:ℂ) + (θ:ℂ)*Complex.I)) = (↑(r^α):ℂ)*phase (α*θ) := by
  rw [Real.rpow_def_of_pos hr,Complex.ofReal_exp,Complex.ofReal_mul,
    phase,Complex.ofReal_mul,← Complex.exp_add]
  congr 1
  ring

end HeunSpectralTrees.Geometry
