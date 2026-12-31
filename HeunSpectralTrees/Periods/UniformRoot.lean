module

public import HeunSpectralTrees.Periods.SmallRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Uniform choice and simplicity of the band pole

The contour radius is chosen before the spectral parameter or the band
parameter. Analyticity includes the endpoint τ = 1.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Bornology Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]}

theorem eval_zero_reverse (hQ : Q.Monic) : Q.reverse.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
  exact hQ

def bandPole (k : ℕ) (Q : ℂ[X]) (r : ℝ) (w : ℂ × ℂ → ℂ) (t τ : ℂ) : Prop :=
  AnalyticAt ℂ w (t, τ) ∧ ‖w (t, τ)‖ < r ∧
  t * w (t, τ) = 1 - τ ^ k * Q.reverse.eval (w (t, τ)) ∧
  t + τ ^ k * Q.reverse.derivative.eval (w (t, τ)) ≠ 0 ∧
  Q.reverse.eval (w (t, τ)) ≠ 0 ∧
  ∀ v : ℂ, ‖v‖ ≤ r → t * v = 1 - τ ^ k * Q.reverse.eval v → v = w (t, τ)

theorem uniform_band_pole (k : ℕ) (hQ : Q.Monic) :
    ∃ (w : ℂ × ℂ → ℂ) (r : ℝ), 0 < r ∧
      ∀ᶠ t in cobounded ℂ, ∀ τ : ℂ, ‖τ ^ k‖ < 2 → bandPole k Q r w t τ := by
  obtain ⟨f, r, hr, _, h⟩ := small_root_local (eval_zero_reverse hQ)
  let u := fun x : ℂ × ℂ => bandArgs k x.1 x.2
  refine ⟨f ∘ u, r, hr, ?_⟩
  filter_upwards [uniform_bandArgs k h, eventually_ne_cobounded 0] with t h₀ ht
  intro τ hτ
  obtain ⟨ha, hb, he, hd, hp, hu⟩ := h₀ τ hτ.le
  have h₁ : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1⁻¹) (t,τ) := analyticAt_fst.inv ht
  have h₂ : AnalyticAt ℂ (fun x : ℂ × ℂ => x.2 ^ k) (t,τ) := analyticAt_snd.pow k
  have hx : AnalyticAt ℂ u (t,τ) :=
    (h₂.mul h₁).prod ((analyticAt_const.sub h₂).mul h₁)
  change AnalyticAt ℂ f (u (t,τ)) at ha
  refine ⟨ha.comp hx, hb, (bandArgs_equation ht).mp he, ?_, hp, ?_⟩
  · intro hh
    apply hd
    change t + τ ^ k * Q.reverse.derivative.eval (f (bandArgs k t τ)) = 0 at hh
    generalize f (bandArgs k t τ) = v at hh ⊢
    simp only [bandArgs]
    field_simp
    linear_combination hh
  · exact fun v hv hv' => hu v hv ((bandArgs_equation ht).mpr hv')

variable {r : ℝ} {w : ℂ × ℂ → ℂ} {t τ : ℂ}

theorem bandPole.zero_iff (h : bandPole k Q r w t τ) (hQ : Q.Monic) :
    w (t,τ) = 0 ↔ τ ^ k = 1 := by
  have hp := eval_zero_reverse hQ
  rcases h with ⟨_, hr, he, _, _, hu⟩
  constructor
  · intro hz
    rw [hz, hp, mul_zero, mul_one] at he
    exact (sub_eq_zero.mp he.symm).symm
  · intro ht
    exact (hu 0 ((norm_zero : ‖(0 : ℂ)‖ = 0).le.trans
      ((norm_nonneg _).trans hr.le)) (by rw [ht, hp]; ring)).symm

theorem bandPole.at_one (k : ℕ) (hQ : Q.Monic)
    (h : ∀ τ : ℂ, ‖τ ^ k‖ < 2 → bandPole k Q r w t τ) :
    Tendsto (fun s => (t + s ^ k * Q.reverse.derivative.eval (w (t,s)))⁻¹)
      (𝓝 1) (𝓝 (t + Q.reverse.derivative.eval 0)⁻¹) := by
  have h₁ := h 1 (by simp)
  have hz := (h₁.zero_iff hQ).mpr (one_pow k)
  have hc : ContinuousAt (fun s => w (t,s)) 1 :=
    h₁.1.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have he := h₁.2.2.2.1
  rw [hz, one_pow, one_mul] at he
  apply band_residue_end _ he k
  rw [← hz]
  exact hc


theorem bandPole.pullback (hk : 0 < k) (hQ : Q.Monic) (hd : Q.natDegree = k + 1)
    (h : ∀ τ : ℂ, ‖τ ^ k‖ < 2 → bandPole k Q r w t τ)
    (hτ : τ ≠ 0) (hτ' : ‖τ ^ k‖ < 1) :
    let z := fun s : ℂ => (w (t,s))⁻¹
    let y := τ * w (t,τ)
    t = z τ - Q.eval (z τ) * y ^ k ∧ z τ * y = τ ∧
    (k : ℂ)⁻¹ * (y / (z τ - t)) * deriv z τ =
      (t + τ ^ k * Q.reverse.derivative.eval (w (t,τ)))⁻¹ := by
  have hv : ‖τ ^ k‖ < 2 := by linarith
  have ha := h τ hv
  have hn : w (t,τ) ≠ 0 := (ha.zero_iff hQ).not.mpr (fun e => by simp [e] at hτ')
  have he := ha.2.2.1
  have hp := ha.2.2.2.2.1
  obtain ⟨hu,hv'⟩ := band_to_cover hd hn he
  have hz : (w (t, τ))⁻¹ - t ≠ 0 := by
    intro hc
    have he' : ((w (t,τ))⁻¹ - t) * w (t,τ) = τ ^ k * Q.reverse.eval (w (t,τ)) := by
      rw [sub_mul, inv_mul_cancel₀ hn, he]
      ring
    rw [hc, zero_mul] at he'
    exact (mul_ne_zero (pow_ne_zero _ hτ) hp) he'.symm
  have hs : AnalyticAt ℂ (fun s : ℂ => w (t,s)) τ :=
    ha.1.comp (analyticAt_const.prod analyticAt_id)
  refine ⟨hu, hv', band_pullback hk hs.differentiableAt hn hz ?_⟩
  filter_upwards [((continuousAt_id.pow k).norm.eventually (gt_mem_nhds hv))] with s hm
  exact (h s hm).2.2.1

end HeunSpectralTrees.Periods
