module

public import HeunSpectralTrees.Finite.HighVirial
public import HeunSpectralTrees.Finite.HighComparison

@[expose] public section

/-! # Integrating both square completions with the signed correction -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} {s : ℝ → Profile k} {r : Fin 6}
    {A E W m₂ q : ℝ → ℝ}

theorem virial_bound (hr : (constants r).HasOrder k) (x : ℝ)
    (hA : 0 ≤ A x) (hE : 0 ≤ E x) (hm : m₂ x ≤ A x+E x/2)
    (hq : -(C*(s x).F*(s x).b*size A E x*Real.sqrt (E x)) ≤ (s x).R*q x)
    (hW : W x ≤ ((s x).datum r hr).W) :
    basic s r hr A E W x ≤ B*E x + spatialTerm s r W x + costDensity s r hr x +
      dVirial s r A E m₂ q x := by
  have h₁ := square_profile (s x) hr (T := size A E x) (t := Real.sqrt (E x))
    (Real.sqrt_nonneg _) hW
  rw [Real.sq_sqrt hE,denom,show size A E x^2 = A x+3/2*E x from
    Real.sq_sqrt (by positivity)] at h₁
  have hJ : 0 ≤ J := by unfold J; norm_num
  have h₂ := mul_le_mul_of_nonneg_left hq (mul_nonneg hJ (s x).hR.le)
  have h₃ := mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg hJ (s x).hR.le)
    (mul_pos (s x).hp (s x).hH).le)
  have h₄ : (s x).R*(s x).ρ = (s x).p*(s x).H := mul_div_cancel₀ _ (s x).hR.ne'
  have h₅ : (s x).G*(s x).v = (s x).F := mul_div_cancel₀ _ (s x).hG.ne'
  unfold basic dVirial spatialTerm costDensity
  linarith only [h₁,h₂,h₃,congrArg (fun z => J*(s x).R*E x*z) h₄,
    congrArg (fun z => multiplier r*E x*z) h₅]

theorem virial_integral (h : Dynamics s) (e : Ends s)
    (hr : (constants r).HasOrder k) (hv : Verified r (constants r).initial)
    (hA : ∀ x, 0 ≤ A x) (hE : ∀ x, 0 ≤ E x)
    (hdA : ∀ x, HasDerivAt A (-2*E x) x) (hdm : ∀ x, HasDerivAt m₂ (2*q x) x)
    (hAb : Tendsto A atBot (𝓝 1)) (hmb : Tendsto m₂ atBot (𝓝 1))
    {u v : ℝ} (hAt : Tendsto A atTop (𝓝 u)) (hmt : Tendsto m₂ atTop (𝓝 v))
    (hm : ∀ x, m₂ x ≤ A x+E x/2)
    (hq : ∀ x, -(C*(s x).F*(s x).b*size A E x*Real.sqrt (E x)) ≤ (s x).R*q x)
    (hW : ∀ x, W x ≤ ((s x).datum r hr).W)
    (hiE : Integrable E) (hiS : Integrable (spatialTerm s r W))
    (hiB : LocallyIntegrable (basic s r hr A E W) volume)
    (hb : ∀ x, 0 ≤ basic s r hr A E W x) :
    Integrable (basic s r hr A E W) ∧
    (∫ x, basic s r hr A E W x) ≤ B*(∫ x, E x)+multiplier r+
      (∫ x, spatialTerm s r W x)+∫ x, costDensity s r hr x := by
  have hiC := (cost_and_log h e hr hv).1
  have hi := hiE.const_mul B
  obtain ⟨hint,hle⟩ := integral_compare hiB hb ((hi.add hiS).add hiC)
    (fun x => virial_derivative h r E q (hdA x) (hdm x))
    (virial_bot e r hAb hmb) (virial_top e r hAt hmt)
    (fun x => virial_bound hr x (hA x) (hE x) (hm x) (hq x) (hW x))
  refine ⟨hint,?_⟩
  rw [integral_add' (hi.add hiS) hiC,integral_add' hi hiS,integral_const_mul] at hle
  linarith only [hle]

end
end HeunSpectralTrees.Finite.High
