module

public import HeunSpectralTrees.Geometry.TipAngular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Open sectors in polar coordinates -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open scoped Real
variable {θ ε x τ : ℝ} {b : ℂ}

/-- Coordinates rounded about a given lift, with the origin removed. -/
def tipSector (θ ε : ℝ) : Set ℂ :=
  {b | b ≠ 0 ∧ ∃ τ ∈ Ioo (-ε) ε, b = (‖b‖:ℂ)*phase (θ+τ)}

theorem polar_in_tipSector (θ : ℝ) (hx : 0 < x) (ht : τ ∈ Ioo (-ε) ε) :
    (x:ℂ)*phase (θ+τ) ∈ tipSector θ ε := by
  refine ⟨norm_pos_iff.mp (by rwa [norm_polar hx]),τ,ht,?_⟩
  rw [norm_polar hx]

theorem tipSector_open (θ : ℝ) (hε : ε < π) : IsOpen (tipSector θ ε) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro b ⟨hb,τ,hτ,he⟩
  have he' : b / phase θ = (‖b‖:ℂ)*phase τ := by
    conv_lhs => lhs; rw [he]
    rw [phase_add,mul_comm (phase θ),← mul_assoc,mul_div_cancel_right₀ _ (phase_ne _)]
  have hc : b / phase θ ∈ Complex.slitPlane := by
    rw [he]
    exact
      (rayLog_polar (θ := θ) (φ := θ+τ)
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ (norm_pos_iff.mpr hb)).2
  have harg : (b / phase θ).arg = τ := by
    have ha := congrArg Complex.im (log_polar (norm_pos_iff.mpr hb)
      (show τ ∈ Ioo (-π) π from ⟨by linarith [hτ.1],by linarith [hτ.2]⟩))
    rw [he']
    simpa only [Complex.log_im,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,
      Complex.ofReal_re,zero_add] using ha
  have ht := (Complex.continuousAt_arg hc).comp (f := fun z : ℂ => z / phase θ)
    (continuousAt_id.div_const _)
  filter_upwards [eventually_ne_nhds hb,ht.eventually (isOpen_Ioo.mem_nhds
    (show (b / phase θ).arg ∈ Ioo (-ε) ε by rwa [harg]))] with z hz h
  refine ⟨hz,(z / phase θ).arg,h,?_⟩
  have hv := Complex.norm_mul_exp_arg_mul_I (z / phase θ)
  rw [norm_div,phase_one,div_one] at hv
  rw [phase_add,mul_comm (phase θ),← mul_assoc,phase,hv,div_mul_cancel₀ _ (phase_ne _)]

theorem tipSector_mem (θ : ℝ) (hε : 0 < ε) :
    ∀ᶠ b in towardAngle θ, b ∈ tipSector θ ε := by
  obtain ⟨hb,hv⟩ := towardAngle_iff.mp (tendsto_id : Tendsto id (towardAngle θ) _)
  have h := (rayArg_limit hv).sub_const θ
  rw [sub_self] at h
  filter_upwards [hb.eventually self_mem_nhdsWithin,h.eventually
    (Ioo_mem_nhds (neg_neg_of_pos hε) hε)] with b hb' ht
  exact ⟨hb',rayArg θ b - θ,ht,by rw [add_sub_cancel,polar_rayArg θ (show b ≠ 0 from hb')]⟩

end HeunSpectralTrees.Geometry
