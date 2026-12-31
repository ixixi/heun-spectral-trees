module

public import HeunSpectralTrees.Periods.TipAction
public import HeunSpectralTrees.Periods.TipCharts
import Mathlib.Tactic.FieldSimp

/-! # The relative action from the moving zero to any nearby lifted point -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {t : ℂ} {Q : ℂ[X]}

theorem tip_action_exists (hk : 2 ≤ k) (hQ : Q.eval t ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ w ∈ closedBall t R, w-t ≠ 0 →
      ∀ y : ℂ, Q.eval w * y^k = w-t →
      ∃ G F : ℂ → ℂ, (∀ z ∈ closedBall t R, AnalyticAt ℂ F z ∧ Q.eval z * F z ^ k = 1) ∧
        (∀ᶠ s in 𝓝 t, G s ^ k = w-s) ∧ tipY k w G F t 1 = y ∧
        ContinuousAt (fun u => tipY k w G F u 1) t ∧
        AnalyticAt ℂ (tipAction k w G F) t ∧ AnalyticAt ℂ (tipC k w G F) t ∧
        ∀ᶠ s in 𝓝 t, HasDerivAt (tipAction k w G F) (-tipC k w G F s) s ∧
          ∀ x ∈ Icc (0:ℝ) 1,
            Q.eval (tipZ k w s x)*tipY k w G F s x ^ k = tipZ k w s x-s := by
  have hk' : 0 < k := by omega
  obtain ⟨F,R,hR,hF⟩ := spatial_factor hk' hQ
  refine ⟨R,hR,?_⟩
  intro w hw hn y hy
  have he := (hF _ hw).2
  have hn' : F w ^ k ≠ 0 := right_ne_zero_of_mul (he.trans_ne one_ne_zero)
  have hf : F w ≠ 0 := fun e => hn' (by rw [e,zero_pow hk'.ne'])
  have hc : (y / F w)^k = w-t := by
    rw [div_pow,div_eq_iff hn',← hy,mul_right_comm,he,one_mul]
  obtain ⟨G,hG,hg⟩ := departure_factor hk hn hc
  obtain ⟨r,hr,hru⟩ := nhds_basis_closedBall.mem_iff.mp (hg.and (closedBall_mem_nhds t hR))
  have hseg (s : ℂ) (hs : s ∈ closedBall t r) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :=
    hF (tipZ k w s x) ((convex_closedBall t R).segment_subset (hru hs).2 hw (tip_segment k w s hx))
  have hd : ∀ᶠ s in 𝓝 t, HasDerivAt (tipAction k w G F) (-tipC k w G F s) s := by
    filter_upwards [ball_mem_nhds t hr] with s hs
    exact tip_derivative hk' (fun _ h => (hru h).1.1) (fun _ h => (hru h).1.2.2)
      (fun u hu x hx => (hseg u hu x hx).1) hs
  have ha : AnalyticAt ℂ (tipAction k w G F) t :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (hd.mono fun _ h => h.differentiableAt)
  refine ⟨G,F,hF,hg.mono (fun _ h => h.2.1),?_,?_,ha,?_,?_⟩
  · simp [tipY,tipZ,hG,div_mul_cancel₀ _ hf]
  · simp only [tipY,tipZ,Complex.ofReal_one,one_pow,one_mul,add_sub_cancel]
    exact hg.self_of_nhds.2.2.continuousAt.mul continuousAt_const
  · exact ha.deriv.neg.congr (hd.mono fun s h => by simp [h.deriv])
  · filter_upwards [hd,closedBall_mem_nhds t hr] with s hs hs'
    exact ⟨hs,fun x hx => tip_cover k Q x (hru hs').1.2.1 (hseg _ hs' _ hx).2⟩

end HeunSpectralTrees.Periods
