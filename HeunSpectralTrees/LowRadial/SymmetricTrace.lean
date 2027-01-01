module

public import HeunSpectralTrees.LowRadial.WedgeTrace
public import HeunSpectralTrees.LowRadial.FieldLimit

@[expose] public section

/-! # The two one-sided values have zero mean normal component -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

variable {t C : ℝ} {T n : ℂ} {F U V : ℂ → ℂ} {γ : ℝ → ℂ}

theorem symmetric_trace (h : WedgeTrace T C F γ t U)
    (g : WedgeTrace (conj T) C F γ t V) (ht : t ∈ Ioo (0:ℝ) 1)
    (hn : n ≠ 0) (hv : ⟪n,deriv γ t⟫ = 0) :
    Tendsto (normalProbe F (γ t) n) (𝓝[>] 0) (𝓝 0) := by
  let v := deriv γ t
  have hd : v ≠ 0 := h.smooth.2.2
  have hr : (n/v).re = 0 := by
    rw [div_eq_mul_inv]
    change normalKernel n v = 0
    rw [kernel_formula,hv,zero_div]
  have hi : (n/v).im ≠ 0 := fun e => div_ne_zero hn hd (Complex.ext hr e)
  have hj : (n/v).im*T.im ≠ 0 := mul_ne_zero hi h.height
  have hl : Tendsto (fun ε : ℝ => F (γ t + ε • n)+F (γ t - ε • n)) (𝓝[>] 0)
      (𝓝 ((C:ℂ)*T/v+C*conj T/v)) := by
    rcases hj.lt_or_gt with hs|hs
    · have hs' : (-n/v).im*(conj T).im < 0 := by simpa [neg_div] using hs
      simpa only [smul_neg,← sub_eq_add_neg] using
        (h.approach ht hs).add (g.approach ht hs')
    · have hs' : (-n/v).im*T.im < 0 := by simpa [neg_div] using hs
      have hs'' : (n/v).im*(conj T).im < 0 := by simpa using hs
      rw [add_comm ((C:ℂ)*T/v)]
      simpa only [smul_neg,← sub_eq_add_neg] using
        (g.approach ht hs'').add (h.approach ht hs')
  have he : (n*((C:ℂ)*T/v+C*conj T/v)).re = 0 := by
    rw [show n*((C:ℂ)*T/v+C*conj T/v) = (n/v)*C*(T+conj T) by ring]
    simp [mul_re,hr]
  have ht' := Complex.continuous_re.continuousAt.tendsto.comp (hl.const_mul n)
  rw [he] at ht'
  exact ht'

end
end HeunSpectralTrees.LowRadial
