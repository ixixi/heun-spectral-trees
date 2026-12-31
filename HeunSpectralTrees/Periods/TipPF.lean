module

public import HeunSpectralTrees.Periods.LoopPeriod
public import HeunSpectralTrees.Periods.ExteriorPF
import Mathlib.Tactic.Ring

/-! # Initial contribution to the relative Picard–Fuchs equation -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t v w s : ℂ} {G F : ℂ → ℂ} {x r R : ℝ}

theorem loop_bracket (hvk : (v^2)^k = 1) (hG : G t ^ k = w-t)
    (hg : G s = G t * (1-(s-t)*(w-t)⁻¹)^((k:ℂ)⁻¹)) :
    let z := loopZ k t v (G t)
    let y := shiftedLift k t s z (loopY k t v (G t) F)
    pathBracket k Q s z y 1 - pathBracket k Q s z y 0 =
      (1-v^2) * (Q.eval w * tipY k w G F s 1 / (w-s)^k) := by
  obtain ⟨h₀,h₁⟩ := loop_base hvk hG
  dsimp only
  simp only [pathBracket,shiftedLift,shiftFactor,invGap,h₀,h₁,loopY,loopU,
    Complex.ofReal_zero,Complex.ofReal_one,chord_zero,chord_one,one_mul,tipY,tipZ,
    one_pow,add_sub_cancel,hg]
  ring

theorem tip_pf (hk : 2 ≤ k) (hd : Q.natDegree = k+1)
    (hR : 0 < R) (hr : 0 < r) (hr₁ : r ≤ 1) (hr₂ : r ≤ R/2)
    (hw : w ∈ closedBall t R) (hsmall : ‖w-t‖ < r^k/2) (hn : w-t ≠ 0)
    (hf : ∀ z ∈ closedBall t R, AnalyticAt ℂ F z ∧ Q.eval z * F z ^ k = 1)
    (hG : ∀ᶠ s in 𝓝 t, G s ^ k = w-s)
    (hg : ∀ᶠ s in 𝓝 t, G s = G t * (1-(s-t)*(w-t)⁻¹)^((k:ℂ)⁻¹)) :
    ∀ᶠ s in 𝓝 t, -alpha k * pfOperator k Q (tipC k w G F) s =
      (k:ℂ)⁻¹ * (Q.eval w * tipY k w G F s 1 / (w-s)^k) := by
  obtain ⟨v,hv,hb,hvk⟩ := chord_choice hk
  have he := loop_period hk hv hb hvk hR hr hr₁ hr₂ hw hsmall hn hf hG hg
  have gt := hG.self_of_nhds
  have hz := loop_contDiff k t v (G t)
  have hpf := compact_pf hk hd.le hz.continuous.continuousOn
    (loopY_continuous hv hb gt hw hf) (fun x _ => hz.differentiable one_ne_zero x)
    (hz.continuous_deriv le_rfl).continuousOn (fun _ hx => loop_ne hv hb gt hn hx)
    (fun _ hx => loop_cover hv hb gt hw hf hx)
  filter_upwards [eventually_eventually_nhds.mpr he,hpf,hg] with s hs hp gs
  have h := pf_congr k Q (f := fun a => (k:ℂ)⁻¹ *
    etaGerm k t (loopZ k t v (G t)) (loopY k t v (G t) F) a)
    (g := fun a => (1-v^2) * tipC k w G F a) hs
  rw [pf_const_mul,pf_const_mul] at h
  rw [loop_bracket hvk gt gs] at hp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hb.symm)
  rw [mul_left_comm,← h,mul_left_comm,hp,mul_left_comm]

end HeunSpectralTrees.Periods
