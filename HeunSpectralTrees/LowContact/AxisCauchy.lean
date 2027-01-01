module

public import HeunSpectralTrees.LowContact.Cancellation

@[expose] public section

/-! # Cauchy transform of length on the axes -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial


variable {k : ℕ} {A B : Fin (k+1) → ℂ → ℂ} {T S : Fin (k+1) → ℂ}
  {ℓ : Fin (k+1) → ℝ} {γ : Fin (k+1) → ℝ → ℂ} {s : ℝ}
  {j : Fin (k+1)} {a z : ℂ}

theorem value_of_sum (h : Joined T S A B ℓ γ s) {d : ℂ}
    (hh : Tendsto (fun R => circulation T A z R - circulation S B z R) atTop
      (𝓝 ((-d⁻¹)*(2*π*Complex.I)))) : axisField ℓ γ z = (π:ℂ)/s / d := by
  have he : -(2*Complex.I*s)*axisField ℓ γ z = (-d⁻¹)*(2*π*Complex.I) :=
    tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hh
      ((eventually_ge_atTop (0:ℝ)).mono fun R hr => (cancel h z hr).symm)
  have hs : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.positive.ne'
  apply mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hs))
  rw [he,div_eq_mul_inv,div_eq_mul_inv]
  field_simp

theorem upper_value (h : Joined T S A B ℓ γ s) (ha : a ∈ W (T j))
    (hm : UniqueAt T A j a) (hn : Miss S B (A j a)) :
    axisField ℓ γ (A j a) = (π:ℂ)/s / deriv (A j) a := by
  have he := (enclosed h.upper (fun i => (h.rise i).ne') ha hm).sub
    (outside h.lower (fun i => (h.fall i).ne) hn)
  rw [orientation,ite_eq_left (h.rise j),one_mul,sub_zero] at he
  exact value_of_sum h he

theorem lower_value (h : Joined T S A B ℓ γ s) (ha : a ∈ W (S j))
    (hm : UniqueAt S B j a) (hn : Miss T A (B j a)) :
    axisField ℓ γ (B j a) = (π:ℂ)/s / deriv (B j) a := by
  have he := (outside h.upper (fun i => (h.rise i).ne') hn).sub
    (enclosed h.lower (fun i => (h.fall i).ne) ha hm)
  rw [orientation,ite_eq_right (h.fall j).not_gt,neg_one_mul,mul_neg,zero_sub,neg_neg] at he
  exact value_of_sum h he

end HeunSpectralTrees.LowContact.Hull
