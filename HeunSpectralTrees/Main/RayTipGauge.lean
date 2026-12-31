module

public import HeunSpectralTrees.Main.RayGauge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Angular frame on a small circle about the moving tip -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Polynomial Set Filter Topology Metric Complex

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {D : ℂ → ℂ}

theorem tip_decay (hk : 1 < k) (hD : ContinuousAt D t) :
    Tendsto (fun p : ℝ × ℝ => (p.1 ^ (k:ℝ)⁻¹)⁻¹ * ‖D (turnPoint t p.1 p.2)‖ * p.1)
      (turnFilter (𝓝[>] (0:ℝ))) (𝓝 0) := by
  have hr : Tendsto (@Prod.fst ℝ ℝ) (turnFilter (𝓝[>] 0)) (𝓝[>] 0) := tendsto_fst
  have hk' : 1 < (k:ℝ) := by exact_mod_cast hk
  have hp : 0 < 1-(k:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hk')
  have h := (hr.mono_right nhdsWithin_le_nhds).rpow_const (Or.inr hp.le)
  rw [Real.zero_rpow hp.ne'] at h
  have hu := h.mul (hD.tendsto.comp ((uniform_tip t).mono_right nhdsWithin_le_nhds)).norm
  rw [zero_mul] at hu
  refine hu.congr' ?_
  filter_upwards [hr.eventually self_mem_nhdsWithin] with p hp
  change p.1 ^ (1-(k:ℝ)⁻¹) * ‖D (turnPoint t p.1 p.2)‖ = _
  rw [Real.rpow_sub (show 0 < p.1 from hp), Real.rpow_one,div_eq_mul_inv]
  ring

theorem tip_frame (hk : 1 < k) (hq : Q.eval t ≠ 0) (hD : ContinuousAt D t) :
    ∃ V b, EndFrame (𝓝[>] 0) k Q t D (-(k:ℝ)⁻¹) V b := by
  have hk' : 0 < k := by omega
  have he : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk'.ne'
  obtain ⟨A,hA⟩ := local_kth_root hk' ((Q.differentiable).analyticAt t) hq
  have hb : A t ≠ 0 := by
    intro h
    exact hq (hA.self_of_nhds.2.symm.trans (by rw [h,zero_pow hk'.ne']))
  have hu := (uniform_tip t).mono_right nhdsWithin_le_nhds
  refine ⟨_,_,endFrame_of_gauge (ρ := fun r => (r ^ (k:ℝ)⁻¹)⁻¹) hb (hA.self_of_nhds.1.continuousAt.tendsto.comp hu)
    ?_ (tip_decay hk hD)⟩
  filter_upwards [self_mem_nhdsWithin,all_angles (hu.eventually
    (hA.and (Q.continuous.continuousAt.eventually_ne hq)))] with r hr h
  change 0 < r at hr
  refine ⟨hr,by positivity,fun θ => ⟨(h θ).1.1,(h θ).2,?_⟩⟩
  have hd : phase (-(k:ℝ)⁻¹ * θ)^k = (phase θ)⁻¹ := by
    rw [← phase_nat_mul,show (k:ℝ)*(-(k:ℝ)⁻¹ * θ) = -θ by field_simp]
    rw [phase,ofReal_neg,neg_mul,Complex.exp_neg]
    rfl
  have hx : A (turnPoint t r θ)^k = Q.eval (turnPoint t r θ) := (h θ).1.2
  have hn := ofReal_ne_zero.mpr hr.ne'
  have hp := phase_ne θ
  rw [angularFrame,mul_pow,mul_pow,hx,hd,ofReal_inv,inv_pow,←ofReal_pow,
    Real.rpow_inv_natCast_pow hr.le hk'.ne',turnPoint,add_sub_cancel_left]
  field_simp

end HeunSpectralTrees.Energy
