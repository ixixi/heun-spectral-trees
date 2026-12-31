module

public import HeunSpectralTrees.Main.RayLocal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Limits on any transverse approach to a regular ray -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex

variable {γ : ℝ → ℂ} {a σ s : ℝ} {F D W V G : ℂ → ℂ} {L R : ℂ}

def perpendicular (γ : ℝ → ℂ) (a σ ε : ℝ) : ℂ :=
  γ a + ε * ((σ:ℂ)*I*deriv γ a)

def bankValue (F : ℂ → ℂ) (γ : ℝ → ℂ) (s σ : ℝ) : ℂ :=
  limUnder (𝓝[>] (0:ℝ)) (fun ε => F (perpendicular γ s σ ε))

def bankTrace (F : ℂ → ℂ) (γ : ℝ → ℂ) (σ s : ℝ) : ℂ :=
  deriv γ s * bankValue F γ s σ

theorem perpendicular_deriv (γ : ℝ → ℂ) (s σ : ℝ) :
    HasDerivAt (perpendicular γ s σ) ((σ:ℂ)*I*deriv γ s) 0 := by
  have h₀ : HasDerivAt (fun r : ℝ => (r:ℂ)) 1 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp
  have h := (h₀.mul_const ((σ:ℂ)*I*deriv γ s)).const_add (γ s)
  rw [one_mul] at h
  exact h

theorem transverse_sign {Z : ℝ → ℂ} {d : ℂ} (hZ : HasDerivAt Z d 0)
    (h₀ : (Z 0).im = 0) (hd : 0 < σ * d.im) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < σ * (Z ε).im := by
  have h : HasDerivAt (fun ε => (Z ε).im) d.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hZ
  filter_upwards [((h.const_mul σ).tendsto_slope_zero_right.eventually (lt_mem_nhds hd)),
    self_mem_nhdsWithin] with ε he hε
  rw [zero_add,h₀,mul_zero,sub_zero,smul_eq_mul] at he
  exact pos_of_mul_pos_right he (inv_nonneg.mpr (le_of_lt hε))

theorem bank_limit {Z : ℝ → ℂ} {d : ℂ}
    (h₁ : DifferentiableAt ℂ W (γ s) ∧ ContinuousAt V (γ s) ∧
      HasDerivAt G (V (γ s) * D (γ s)) (γ s))
    (h₂ : W (γ s) = (s-a:ℝ) ∧ deriv W (γ s) * deriv γ s = 1 ∧ V (γ s) = deriv γ s)
    (h₃ : ∀ᶠ z in 𝓝 (γ s),
      (0 < (W z).im → V z * F z = G z + L) ∧ ((W z).im < 0 → V z * F z = G z + R))
    (hZ : HasDerivAt Z d 0) (h₀ : Z 0 = γ s) (hd : 0 < σ * (d/deriv γ s).im) :
    Tendsto (fun ε => F (Z ε)) (𝓝[>] (0:ℝ))
      (𝓝 ((G (γ s) + if 0 < σ then L else R)/deriv γ s)) := by
  have hv := right_ne_zero_of_mul (h₂.2.1.trans_ne one_ne_zero)
  have hn : V (γ s) ≠ 0 := h₂.2.2.trans_ne hv
  have hder := h₁.1.hasDerivAt.comp_of_eq 0 hZ h₀.symm
  have hder' : HasDerivAt (W ∘ Z) (d/deriv γ s) 0 := by
    have he : deriv W (γ s) = (deriv γ s)⁻¹ := (eq_inv_of_mul_eq_one_left h₂.2.1)
    simpa only [he,div_eq_mul_inv,mul_comm] using hder
  have hs := transverse_sign hder' (by rw [Function.comp_apply,h₀,h₂.1,ofReal_im]) hd
  have hz : Tendsto Z (𝓝[>] 0) (𝓝 (γ s)) := by
    rw [← h₀]
    exact hZ.continuousAt.continuousWithinAt
  have ht := (((h₁.2.2.continuousAt.tendsto.comp hz).add_const
    (if 0 < σ then L else R)).div (h₁.2.1.tendsto.comp hz) hn)
  rw [h₂.2.2] at ht
  refine ht.congr' ?_
  filter_upwards [hs,hz.eventually h₃,hz.eventually (h₁.2.1.eventually_ne hn)] with ε he h hne
  apply (div_eq_iff hne).mpr
  rw [mul_comm]
  rcases mul_pos_iff.mp he with h' | h'
  · rw [ite_eq_left h'.1]
    exact (h.1 h'.2).symm
  · rw [ite_eq_right (not_lt.mpr h'.1.le)]
    exact (h.2 h'.2).symm

theorem BankChart.local_trace (h : BankChart F D γ a W V G L R) (hc : Continuous γ)
    (hs : σ ≠ 0) :
    ∀ᶠ s in 𝓝 a, bankTrace F γ σ s = G (γ s) + if 0 < σ then L else R := by
  filter_upwards [h.line,hc.continuousAt.eventually h.regular,
    hc.continuousAt.eventually (eventually_eventually_nhds.mpr h.values)] with s h₂ h₁ h₃
  have hv := right_ne_zero_of_mul (h₂.2.1.trans_ne one_ne_zero)
  have ht := bank_limit (σ := σ) h₁ h₂ h₃ (perpendicular_deriv γ s σ)
    (by simp [perpendicular]) (by
      rw [mul_div_cancel_right₀ _ hv]
      simpa using mul_self_pos.mpr hs)
  unfold bankTrace bankValue
  rw [ht.limUnder_eq,mul_div_cancel₀ _ hv]

theorem BankChart.transverse (h : BankChart F D γ a W V G L R) (hc : Continuous γ)
    {Z : ℝ → ℂ} {d : ℂ} (hZ : HasDerivAt Z d 0) (h₀ : Z 0 = γ a)
    (hd : 0 < σ * (d/deriv γ a).im) :
    Tendsto (fun ε => F (Z ε)) (𝓝[>] (0:ℝ)) (𝓝 (bankValue F γ a σ)) := by
  have hs := left_ne_zero_of_mul hd.ne'
  have hv := right_ne_zero_of_mul (h.line.self_of_nhds.2.1.trans_ne one_ne_zero)
  have he := (h.local_trace hc hs).self_of_nhds
  unfold bankTrace at he
  rw [← mul_div_cancel_left₀ (bankValue F γ a σ) hv,he]
  exact bank_limit h.regular.self_of_nhds h.line.self_of_nhds h.values hZ h₀ hd

end HeunSpectralTrees.Energy
