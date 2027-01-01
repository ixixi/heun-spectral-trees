module

public import HeunSpectralTrees.Finite.HighSchwarzPrimitive
public import HeunSpectralTrees.Finite.HighSchwarzEnd

@[expose] public section

/-! # Normalization at the apex, uniformly up to the boundary -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

variable {k : ℕ} {r : ℝ}

theorem U_scale (hk : 1 < k) (hr : 0 < r) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atBot, ∀ y : ℝ,
      ‖U k r (x+y*I)-r*exp (x+y*I)‖ ≤ ε*Real.exp x := by
  obtain ⟨b,hb⟩ := eventually_atBot.mp (scaled_end (k := k) (by omega) r ε he)
  filter_upwards [eventually_le_atBot b] with x hx
  intro y
  let g := fun t : ℝ => (r:ℂ)*exp (t+y*I)
  have heq : g = fun t : ℝ => (r:ℂ)*exp (y*I)*(Real.exp t:ℂ) := by
    funext t
    dsimp [g]
    rw [exp_add,ofReal_exp]
    ring
  have hg : IntegrableOn g (Iic x) := by
    rw [heq]
    exact (integrableOn_exp_Iic x).ofReal.const_mul _
  have hi : (∫ t in Iic x, g t) = r*exp (x+y*I) := by
    rw [heq,integral_const_mul,integral_complex_ofReal,integral_exp_Iic,ofReal_exp,exp_add]
    ring
  rw [U_line,← hi,← integral_sub (D_integrable hk hr y x) hg]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_exp_Iic,← integral_const_mul]
  apply integral_mono_ae ((D_integrable hk hr y x).sub hg).norm
    ((integrableOn_exp_Iic x).const_mul ε)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  have hh := hb t ((mem_Iic.mp ht).trans hx) ((t:ℂ)+y*I) (by simp)
  rw [← D_scaled] at hh
  have hc := mul_le_mul_of_nonneg_right hh (norm_nonneg (exp ((t:ℂ)+y*I)))
  rw [← norm_mul,sub_mul,div_mul_cancel₀ _ (exp_ne_zero _),norm_exp] at hc
  simpa [Low.lineAt,g] using hc

theorem U_bot (hk : 1 < k) (hr : 0 < r) :
    Low.EndsAtZero (U k r) 0 (π/k) atBot := by
  intro ε he
  have h := Real.tendsto_exp_atBot.const_mul (1+r)
  rw [mul_zero] at h
  filter_upwards [U_scale hk hr 1 zero_lt_one,h.eventually (gt_mem_nhds he)] with x hx hx'
  intro y _
  have hh := (norm_le_norm_sub_add (U k r (x+y*I)) (r*exp (x+y*I))).trans
    (add_le_add_left (hx y) _)
  rw [norm_mul,norm_real,Real.norm_of_nonneg hr.le,norm_exp] at hh
  simp only [add_re,mul_I_re,ofReal_re,ofReal_im,neg_zero,add_zero] at hh
  change (1+r)*Real.exp x < ε at hx'
  exact hh.trans (by linarith)

end
end HeunSpectralTrees.Finite.High.Strip
