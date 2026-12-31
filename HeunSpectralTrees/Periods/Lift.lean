module

public import HeunSpectralTrees.Periods.PoleMoment
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The lifted path over the band interval

The complex derivative of the reciprocal root gives the real parametrized
derivative on the interval. Neither end is used in a change of variables.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {r : ℝ} {w : ℂ × ℂ → ℂ} {t : ℂ}

def bandZ (w : ℂ × ℂ → ℂ) (t : ℂ) (x : ℝ) := (w (t, x))⁻¹

def bandY (w : ℂ × ℂ → ℂ) (t : ℂ) (x : ℝ) := (x : ℂ) * w (t, x)

def etaDensity (k : ℕ) (t : ℂ) (z y : ℝ → ℂ) (x : ℝ) :=
  (k : ℂ)⁻¹ * (y x / (z x - t)) * deriv z x

def bandResidue (k : ℕ) (Q : ℂ[X]) (w : ℂ × ℂ → ℂ) (t : ℂ) (x : ℝ) :=
  (t + (x : ℂ)^k * Q.reverse.derivative.eval (w (t,x)))⁻¹

def onBand (k : ℕ) (Q : ℂ[X]) (r : ℝ) (w : ℂ × ℂ → ℂ) (t : ℂ) : Prop :=
  ∀ τ : ℂ, ‖τ ^ k‖ < 2 → bandPole k Q r w t τ

theorem norm_parameter_lt (hk : 0 < k) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖(x : ℂ) ^ k‖ < 1 := by
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
  exact pow_lt_one₀ hx.1.le hx.2 hk.ne'

theorem onBand.nonzero (h : onBand k Q r w t) (hk : 0 < k) (hQ : Q.Monic)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : w (t,x) ≠ 0 := by
  have hτ := norm_parameter_lt hk hx
  exact ((h x (by linarith)).zero_iff hQ).not.mpr (fun e => by simp [e] at hτ)

theorem onBand.start (h : onBand k Q r w t) (hk : 0 < k) :
    bandZ w t 0 = t ∧ bandY w t 0 = 0 := by
  have he := (h 0 (by simp [zero_pow hk.ne'])).2.2.1
  rw [zero_pow hk.ne', zero_mul, sub_zero] at he
  simp [bandZ, bandY, inv_eq_of_mul_eq_one_left he]

theorem onBand.limit (h : onBand k Q r w t) (hk : 0 < k) (hQ : Q.Monic) :
    Tendsto (bandZ w t) (𝓝[<] 1) (cobounded ℂ) ∧
    Tendsto (fun x => bandZ w t x * bandY w t x) (𝓝[<] 1) (𝓝 1) := by
  have h₁ := h 1 (by simp)
  have hz := (h₁.zero_iff hQ).mpr (one_pow k)
  have hc : ContinuousAt (fun s => w (t,s)) 1 :=
    h₁.1.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have ho : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  have hi : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  constructor
  · apply tendsto_inv₀_nhdsNE_zero.comp (f := fun x : ℝ => w (t,x))
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hz ▸ hc.tendsto.comp hi, ho.mono fun _ hx => h.nonzero hk hQ hx⟩
  · apply hi.congr'
    filter_upwards [ho] with x hx
    rw [bandZ, bandY, mul_comm (x : ℂ), inv_mul_cancel_left₀ (h.nonzero hk hQ hx)]

theorem onBand.pullback (h : onBand k Q r w t) (hk : 0 < k) (hQ : Q.Monic)
    (hd : Q.natDegree = k + 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    t = bandZ w t x - Q.eval (bandZ w t x) * bandY w t x ^ k ∧
    bandZ w t x * bandY w t x = x ∧
    etaDensity k t (bandZ w t) (bandY w t) x = bandResidue k Q w t x := by
  have hp := norm_parameter_lt hk hx
  obtain ⟨he, hz, he'⟩ := bandPole.pullback hk hQ hd h
    (Complex.ofReal_ne_zero.mpr hx.1.ne') hp
  have hf : AnalyticAt ℂ (fun s : ℂ => w (t,s)) x :=
    (h x (by linarith)).1.comp (analyticAt_const.prod analyticAt_id)
  have ha := (hf.differentiableAt.inv (h.nonzero hk hQ hx)).hasDerivAt.comp_ofReal
  refine ⟨he, hz, ?_⟩
  unfold etaDensity
  change HasDerivAt (bandZ w t) _ x at ha
  rw [ha.deriv]
  exact he'

theorem onBand.residue_continuous (h : onBand k Q r w t) :
    ContinuousOn (bandResidue k Q w t) (Icc (0 : ℝ) 1) := by
  intro x hx
  have hx' : ‖(x : ℂ)^k‖ < 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact (pow_le_one₀ hx.1 hx.2).trans_lt (by norm_num)
  have hv := h x hx'
  have hc : ContinuousAt (fun s : ℝ => w (t,s)) x :=
    hv.1.continuousAt.tendsto.comp ((tendsto_const_nhds (x := t)).prodMk_nhds (Complex.continuous_ofReal.tendsto x))
  exact ((continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.pow k).mul
    ((Q.reverse.derivative.hasDerivAt _).continuousAt.comp hc))).inv₀ hv.2.2.2.1).continuousWithinAt

theorem onBand.integrable (h : onBand k Q r w t) (hk : 0 < k) (hQ : Q.Monic)
    (hd : Q.natDegree = k + 1) :
    IntervalIntegrable (etaDensity k t (bandZ w t) (bandY w t)) volume 0 1 := by
  apply (h.residue_continuous.intervalIntegrable_of_Icc zero_le_one).congr_uIoo
  rw [uIoo_of_le zero_le_one]
  exact fun _ hx => (h.pullback hk hQ hd hx).2.2.symm


/-- The parametrized relative period branch obtained from the band.
All inputs besides the operator are quantified in the conclusion. -/
theorem exterior_relative_period (A : Operator k) (hk : 0 < k) :
    ∃ (w : ℂ × ℂ → ℂ) (r : ℝ), 0 < r ∧ ∀ᶠ t in cobounded ℂ,
      onBand k (A.Q k) r w t ∧
      bandZ w t 0 = t ∧ bandY w t 0 = 0 ∧
      Tendsto (bandZ w t) (𝓝[<] 1) (cobounded ℂ) ∧
      Tendsto (fun x => bandZ w t x * bandY w t x) (𝓝[<] 1) (𝓝 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, t = bandZ w t x - (A.Q k).eval (bandZ w t x) * bandY w t x ^ k ∧
        bandZ w t x * bandY w t x = x) ∧
      IntervalIntegrable (etaDensity k t (bandZ w t) (bandY w t)) volume 0 1 ∧
      HasSum (fun m : ℕ => A.moment m / t ^ (m+1))
        (∫ x in (0 : ℝ)..1, etaDensity k t (bandZ w t) (bandY w t) x) := by
  obtain ⟨v, R, hr, h⟩ := exterior_pole_formula A
  refine ⟨v, R, hr, ?_⟩
  filter_upwards [h] with s hs
  have hp : onBand k (A.Q k) R v s := hs.1
  obtain ⟨ha, hb⟩ := hp.start hk
  obtain ⟨hc, hd⟩ := hp.limit hk A.monic
  refine ⟨hp, ha, hb, hc, hd, ?_, hp.integrable hk A.monic A.degree_top, ?_⟩
  · intro x hx
    have hx' := hp.pullback hk A.monic A.degree_top hx
    exact ⟨hx'.1, hx'.2.1⟩
  · have he : (∫ x in (0 : ℝ)..1, etaDensity k s (bandZ v s) (bandY v s) x) =
        ∫ x in (0 : ℝ)..1, bandResidue k (A.Q k) v s x :=
      intervalIntegral.integral_congr_Ioo_of_le zero_le_one <|
        fun _ hx => (hp.pullback hk A.monic A.degree_top hx).2.2
    rw [he]
    exact hs.2

end HeunSpectralTrees.Periods
