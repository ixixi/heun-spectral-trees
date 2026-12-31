module

public import HeunSpectralTrees.Main.RayGauge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Angular frame about infinity -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Polynomial Set Filter Topology Metric Complex Bornology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {D F : ℂ → ℂ} {ξ : Fin (k+1) → ℂ}

theorem centered_leading (hξ : Q.roots = ↑(List.ofFn ξ)) (hQ : Q.Monic) (t : ℂ) :
    Tendsto (fun z => Q.eval z/(z-t)^(k+1)) (cobounded ℂ) (𝓝 1) := by
  have h := (monic_at_cobounded hξ hQ).div ((linear_at_cobounded t).pow (k+1))
    (one_pow (k+1) |>.trans_ne (one_ne_zero : (1:ℂ) ≠ 0))
  rw [one_pow,div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_cobounded (0:ℂ)] with z hz
  simp only [Pi.div_apply,div_pow,div_div_div_cancel_right₀ (pow_ne_zero _ hz)]

theorem end_decay {b : ℂ}
    (hD : Tendsto (fun z => z^3 * D z) (cobounded ℂ) (𝓝 b)) (t : ℂ) :
    Tendsto (fun p : ℝ × ℝ => p.1 * ‖D (turnPoint t p.1 p.2)‖ * p.1)
      (turnFilter atTop) (𝓝 0) := by
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_inv]
    exact tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
  have h : Tendsto (fun z => (z-t)^2 * D z) (cobounded ℂ) (𝓝 0) := by
    have hh := (((linear_at_cobounded t).pow 2).mul hD).mul hi
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ne_cobounded (0:ℂ)] with z hz
    field_simp
  have hu := (h.comp (uniform_end t)).norm
  rw [norm_zero] at hu
  refine hu.congr' ?_
  filter_upwards [(show Tendsto (@Prod.fst ℝ ℝ) (turnFilter atTop) atTop from tendsto_fst).eventually
    (eventually_gt_atTop 0)] with p hp
  simp only [Function.comp_apply,norm_mul,norm_pow,turn_radius _ _ hp]
  ring

theorem end_frame (hk : 0 < k) (hξ : Q.roots = ↑(List.ofFn ξ)) (hQ : Q.Monic)
    (ht : F t = 0) (hs : (∑ j, F (ξ j)) = 0) (hl : (∑ j, ξ j * F (ξ j)) = 0) :
    ∃ V b, EndFrame atTop k Q t (rationalPart ξ t F) 1 V b := by
  let U := fun z => Q.eval z / (z-t)^(k+1)
  obtain ⟨B,hB⟩ := local_kth_root hk (show AnalyticAt ℂ id (1:ℂ) from analyticAt_id) one_ne_zero
  have hb : B 1 ≠ 0 := by
    intro h
    have he : B 1 ^ k = 1 := hB.self_of_nhds.2
    rw [h,zero_pow hk.ne'] at he
    exact zero_ne_one he
  have hu : Tendsto (fun p : ℝ × ℝ => U (turnPoint t p.1 p.2)) (turnFilter atTop) (𝓝 1) :=
    (centered_leading hξ hQ t).comp (uniform_end t)
  refine ⟨_,_,endFrame_of_gauge (A := fun z => B (U z)) (ρ := id) hb
    (hB.self_of_nhds.1.continuousAt.tendsto.comp hu) ?_
    (end_decay (neutral_decay ht hs hl) t)⟩
  filter_upwards [eventually_gt_atTop 0,all_angles (hu.eventually hB),
    all_angles (hu.eventually_ne one_ne_zero)] with r hr h hne
  refine ⟨hr,hr,fun θ => ?_⟩
  let z := turnPoint t r θ
  have h₀ : U z ≠ 0 := hne θ
  have hx : z - t ≠ 0 := norm_pos_iff.mp ((turn_radius t θ hr).trans_gt hr)
  have hU : DifferentiableAt ℂ U z := (Q.differentiable z).div
    ((differentiableAt_id.sub_const t).pow _) (pow_ne_zero _ hx)
  have hB' : B (U z) ^ k = Q.eval z/(z-t)^(k+1) := (h θ).2
  refine ⟨(h θ).1.comp z hU,fun hq => h₀ (by unfold U; rw [show Q.eval z = 0 from hq,zero_div]),?_⟩
  have he : angularFrame t (fun z => B (U z)) id 1 r θ = B (U z) * (z-t) := by
    unfold angularFrame z turnPoint
    rw [id_eq,one_mul,add_sub_cancel_left,mul_assoc]
  rw [he,mul_pow,hB',mul_assoc,pow_succ,div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hx) hx)]

end HeunSpectralTrees.Energy
