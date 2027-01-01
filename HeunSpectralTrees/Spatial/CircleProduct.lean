module

public import HeunSpectralTrees.Spatial.CircleExpansion

@[expose] public section

/-! # Angular coefficients of a product involving the piecewise derivative -/

namespace HeunSpectralTrees.Spatial.Circle

open MeasureTheory Real Set
open scoped ComplexConjugate

noncomputable section

theorem product_series {v d : ℝ → ℂ} (hv : Continuous v) (hi : Regular d) (j : ℤ) :
    HasSum (fun n : ℤ => coeff v (j-n) * coeff d n) (coeff (fun θ => v θ * d θ) j) := by
  let h := fun θ : ℝ => Complex.exp (-Complex.I*(j:ℂ)*θ) * conj (v θ)
  have hh : Continuous h := by unfold h; fun_prop
  have he (n : ℤ) : conj (coeff h n) = coeff v (j-n) := by
    unfold h
    rw [coeff_shift,coeff_conj,starRingEnd_self_apply,neg_sub]
  have hu (θ : ℝ) : conj (h θ) * d θ =
      v θ * d θ * Complex.exp (Complex.I * (j:ℂ) * θ) := by
    unfold h
    rw [map_mul,starRingEnd_self_apply,← Complex.exp_conj,map_mul,map_mul,
      map_neg,Complex.conj_I,neg_neg,map_intCast,Complex.conj_ofReal]
    ring
  have p := parseval (continuous_regular hh) hi
  simp only [he,hu] at p
  exact p

theorem product_coeff {f d : ℝ → ℂ} {v : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2*π)) (hi : Regular d) (s : Finset ℝ)
    (hd : ∀ θ ∈ Ioo 0 (2*π), θ ∉ s → HasDerivAt f (d θ) θ)
    (hv : Continuous v) (j : ℤ) :
    HasSum (fun n : ℤ => -Complex.I*(n:ℂ)*coeff (fun y => (v y:ℂ)) (j-n)*coeff f n)
      (coeff (fun y => (v y:ℂ)*d y) j) := by
  have h := product_series (Complex.continuous_ofReal.comp hv) hi j
  refine h.congr_fun fun n => ?_
  rw [coeff_derivative hf hp hi s hd n]
  simp only [Function.comp_def]
  ring

end
end HeunSpectralTrees.Spatial.Circle
