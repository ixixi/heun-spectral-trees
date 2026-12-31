module

public import HeunSpectralTrees.Periods.LoopTransport
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The loop integral is a nonzero multiple of the initial differential period -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t v w s : ℂ} {G F : ℂ → ℂ} {x r R : ℝ}

theorem loop_shift_ends (hv : (v^2)^k = 1) (hg : G t ^ k = w-t)
    (gs : G s = G t * (1-(s-t)*(w-t)⁻¹)^((k:ℂ)⁻¹)) :
    let z := loopZ k t v (G t)
    let f := shiftedLift k t s z (loopU v (G t))
    f 0 = v^2*G s ∧ f 1 = G s := by
  obtain ⟨h₀,h₁⟩ := loop_base hv hg
  dsimp only
  simp only [shiftedLift,shiftFactor,invGap,h₀,h₁,loopU,Complex.ofReal_zero,
    Complex.ofReal_one,chord_zero,chord_one,one_mul,mul_assoc]
  exact ⟨congrArg (fun u => v^2*u) gs.symm,gs.symm⟩

theorem loop_primitive_ends (hk : 0 < k) (hv : ‖v‖ = 1)
    (hvk : (v^2)^k = 1) (hg : G s ^ k = w-s) (hn : w-s ≠ 0) (hr : ‖G s‖ < r)
    {P : ℂ → ℂ} (h₀ : P 0 = 0)
    (hP : ∀ u ∈ ball (0:ℂ) r, HasDerivAt P (startEta k s F u) u) :
    P (G s) - P (v^2*G s) = (1-v^2) * tipC k w G F s := by
  let H := fun u => v^2 * G u
  have he : H s ^ k = w-s := by unfold H; rw [mul_pow,hvk,hg,one_mul]
  have hh : ‖H s‖ < r := by simpa [H,norm_mul,norm_pow,hv] using hr
  have hp : P (v^2*G s) = v^2 * P (G s) := by
    rw [← start_eta_integral he hh h₀ hP,← start_eta_integral hg hr h₀ hP,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp [tipEta,H,mul_assoc]
  rw [hp,tipC_eq hk hn,start_eta_integral hg hr h₀ hP,sub_mul,one_mul]

theorem loop_period (hk : 2 ≤ k) (hv : ‖v‖ = 1) (hb : v^2 ≠ 1) (hvk : (v^2)^k = 1)
    (hR : 0 < R) (hr : 0 < r) (hr₁ : r ≤ 1) (hr₂ : r ≤ R/2)
    (hw : w ∈ closedBall t R) (hsmall : ‖w-t‖ < r^k/2) (hn : w-t ≠ 0)
    (hf : ∀ z ∈ closedBall t R, AnalyticAt ℂ F z ∧ Q.eval z * F z ^ k = 1)
    (hG : ∀ᶠ s in 𝓝 t, G s ^ k = w-s)
    (hg : ∀ᶠ s in 𝓝 t, G s = G t * (1-(s-t)*(w-t)⁻¹)^((k:ℂ)⁻¹)) :
    ∀ᶠ s in 𝓝 t, (k:ℂ)⁻¹*etaGerm k t (loopZ k t v (G t)) (loopY k t v (G t) F) s =
      (1-v^2) * tipC k w G F s := by
  have hk' : 0 < k := by omega
  have gt := hG.self_of_nhds
  let z := loopZ k t v (G t)
  let u := loopU v (G t)
  let y := loopY k t v (G t) F
  have hz : ContDiff ℝ 1 z := loop_contDiff _ _ _ _
  have hy : ContinuousOn y (Icc 0 1) := loopY_continuous hv hb gt hw hf
  have h₁ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : z x-t ≠ 0 := loop_ne hv hb gt hn hx
  have hc : ContinuousOn (invGap t z) (Icc 0 1) :=
    (hz.continuous.continuousOn.sub continuousOn_const).inv₀ h₁
  obtain ⟨a,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hA : 0 < max 1 a := zero_lt_one.trans_le (le_max_left _ _)
  have ha' := fun x hx => (ha x hx).trans (le_max_right (1:ℝ) a)
  have h₂ := fun x hx => ha' x (Ioo_subset_Icc_self hx)
  have h₃ := fun x hx => h₁ x (Ioo_subset_Icc_self hx)
  have hd := hz.continuous_deriv le_rfl
  have hi : Integrable (pathDensity t z y) pathMeasure :=
    (((hy.div (hz.continuous.continuousOn.sub continuousOn_const) h₁).mul
      hd.continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  filter_upwards [hG,hg,ball_mem_nhds t (half_pos hR),ball_mem_nhds t (half_pos (pow_pos hr k)),
    ball_mem_nhds t (by positivity : 0 < 1/(2*max 1 a))] with s gs gs' hsr hs hs'
  let f := shiftedLift k t s z u
  have hu (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : shiftFactor t s z x ∈ Complex.slitPlane :=
    transport_slit hA (ball_subset_closedBall hs') (ha' x hx)
  have hs₁ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : z x-s ≠ 0 := by
    rw [shift_gap s (h₁ x hx)]
    exact mul_ne_zero (h₁ x hx) (Complex.slitPlane_ne_zero (hu x hx))
  have hp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : f x^k = z x-s :=
    loop_shift_power hk' (h₁ x hx) (by simp [z,loopZ,u])
  have hb' (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖f x‖ < r := by
    rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hk'.ne',← norm_pow,hp x hx]
    rw [mem_ball,dist_eq_norm] at hs
    have hh : ‖z x-t‖ ≤ ‖w-t‖ := loop_bound hv hb gt hx
    linarith [norm_sub_le (z x-t) (s-t),show ‖z x-t-(s-t)‖ = ‖z x-s‖ by rw [sub_sub_sub_cancel_right]]
  have hd' (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : DifferentiableAt ℝ f x :=
    loop_shift_diff k (hz.differentiable one_ne_zero x) (by unfold u loopU chord; fun_prop)
      (h₁ x hx) (hu x hx)
  have he : shiftedLift k t s z y = fun x => f x * F (z x) := by
    funext x
    simp only [f,shiftedLift,y,loopY,u,z]
    ring
  have hi' := shifted_integrable k hA (hc.mono Ioo_subset_Icc_self) h₂ h₃ hi hs'
  rw [he] at hi'
  obtain ⟨P,h₀,hP⟩ := start_eta_primitive hk' hr₁ hr₂
    (F := F) (t := s) (fun b h => (hf b (by
      rw [mem_ball] at hsr
      rw [mem_closedBall] at h ⊢
      linarith [dist_triangle b s t])).1)
  have hg' : f 0 = v^2*G s ∧ f 1 = G s := loop_shift_ends hvk gt gs'
  have ht := hs₁ 1 (right_mem_Icc.mpr zero_le_one)
  have hw' : z 1 = w := (loop_base hvk gt).2
  rw [hw'] at ht
  have hsg : ‖G s‖ < r := hg'.2 ▸ hb' 1 (right_mem_Icc.mpr zero_le_one)
  change (k:ℂ)⁻¹ * etaGerm k t z y s = _
  rw [eta_integral k hA h₂ h₃ hs',he,
    loop_primitive_integral hk' (fun x _ => hz.differentiable one_ne_zero x) hd' hp
      (fun x hx => hs₁ x (Ioo_subset_Icc_self hx)) hb' hP hi',hg'.1,hg'.2]
  exact loop_primitive_ends hk' hv hvk gs ht hsg h₀ hP

end HeunSpectralTrees.Periods
