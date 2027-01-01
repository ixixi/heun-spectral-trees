module

public import HeunSpectralTrees.Spatial.Schwarz

@[expose] public section

/-! # Exact dual norm, including the case of zero magnitude -/

namespace HeunSpectralTrees.Spatial

open Real Set
open scoped ComplexConjugate

noncomputable section

def representing (x y a b : ℝ) (n : ℤ) :=
  conj (response x y a b n) / ((penalty n:ℝ):ℂ)

theorem representing_energy (x y a b : ℝ) :
    fourierEnergy (representing x y a b) = dualTerm x y a b := by
  funext n
  rw [fourierEnergy,dualTerm,representing,norm_div,RCLike.norm_conj,Complex.norm_real,
    Real.norm_eq_abs,div_pow,sq_abs]
  by_cases hn : penalty n = 0
  · simp [hn]
  field_simp

theorem representing_action (x y a b : ℝ) :
    action x y a b (representing x y a b) = fun n => (dualTerm x y a b n : ℂ) := by
  funext n
  by_cases hn : n=0 ∨ n=1
  · rcases hn with h|h <;> subst n <;> simp [action,dualTerm,penalty]
  rw [action,ite_eq_right hn,representing,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,
    dualTerm,Complex.ofReal_div,Complex.sq_norm]

theorem exact_norm {x y : ℝ} (a b : ℝ) (hx : 0 < x) (hy : 0 < y) (hs : x+y ≤ 1) :
    IsLeast {L : ℝ | 0 ≤ L ∧ ∀ (c : ℤ → ℂ) (E : ℝ) (z : ℂ), HasSum (fourierEnergy c) E →
      HasSum (action x y a b c) z → ‖z‖ ≤ L*√E} (√(magnitude x y a b)) := by
  refine ⟨⟨Real.sqrt_nonneg _,fun _ _ _ hc hz => action_bound hx hy hs hc hz⟩,?_⟩
  intro L hL
  have hm := magnitude_sum a b hx hy hs
  have he := representing_energy x y a b
  have ha := representing_action x y a b
  have h := hL.2 (representing x y a b) (magnitude x y a b) (magnitude x y a b)
    (by rw [he]; exact hm) (by rw [ha]; exact Complex.hasSum_ofReal.mpr hm)
  have hn := magnitude_nonneg a b hx hy hs
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] at h
  rcases hn.eq_or_lt with hz|hp
  · rw [← hz,Real.sqrt_zero]
    exact hL.1
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 hp)
  rw [Real.mul_self_sqrt hn]
  exact h

end
end HeunSpectralTrees.Spatial
