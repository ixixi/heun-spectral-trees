module

public import HeunSpectralTrees.Band.Average
public import HeunSpectralTrees.Band.Limits
public import HeunSpectralTrees.Band.Trace

/-! # Holomorphic moments of the actual spectral measures -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial MeasureTheory Filter Topology
variable {k : ℕ} (B : Operator k)

theorem continuous_symbolEntry (d : ℤ) :
    Continuous (fun x : ℝ => B.symbolEntry x d) := by
  unfold symbolEntry
  exact continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.pow _))

theorem continuous_symbol_pow_coeff (m : ℕ) (d : ℤ) :
    Continuous (fun x : ℝ => (B.symbol x ^ m).coeff (-d)) := by
  induction m generalizing d with
  | zero => simp only [pow_zero]; exact continuous_const
  | succ m ih =>
    simp only [symbol_pow_coeff_succ]
    exact continuous_finsetSum _ fun e _ => (B.continuous_symbolEntry e).mul (ih _)

def moment (m : ℕ) : ℂ := ∫ x in (0 : ℝ)..1, (B.symbol x ^ m).coeff 0

theorem CoefficientsTendsto.moments {A : ℕ → Operator k} {N : ℕ → ℕ}
    (hA : CoefficientsTendsto A B) (hN : Tendsto N atTop atTop) (m : ℕ) :
    Tendsto (fun a => ∫ z, z^m ∂((A a).spectralMeasure (N a) : Measure ℂ))
      atTop (𝓝 (B.moment m)) := by
  simp_rw [spectral_moment, Matrix.trace, Matrix.diag_apply, Operator.moment]
  have hf := B.continuous_symbol_pow_coeff m 0
  rw [neg_zero] at hf
  refine moving_average hN (fun a i => ((A a).matrix (N a)^m) i i) hf ?_
  intro φ hφ i τ _ hi
  have hsub : CoefficientsTendsto (A ∘ φ) B :=
    fun j hj l hl => (hA j hj l hl).comp hφ.tendsto_atTop
  exact hsub.diagonal (hN.comp hφ.tendsto_atTop) i hi m

theorem moments (m : ℕ) :
    Tendsto (fun n => ∫ z, z^m ∂(B.spectralMeasure n : Measure ℂ))
      atTop (𝓝 (B.moment m)) := by
  have hc : CoefficientsTendsto (fun _ => B) B := fun _ _ _ _ => tendsto_const_nhds
  exact CoefficientsTendsto.moments B hc tendsto_id m

end HeunSpectralTrees.Operator
