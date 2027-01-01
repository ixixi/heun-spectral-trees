module

public import HeunSpectralTrees.Finite.LowShoreCycle

@[expose] public section

/-! # Normalization of the signed area form -/

namespace HeunSpectralTrees.Finite.Low

open scoped ComplexConjugate
open Complex

noncomputable section

def pairs {n : ℕ} (V : Fin n → ℂ) := ∑ i, ∑ j, if i < j then conj (V i)*V j else 0

def signedForm {n : ℕ} (k : ℕ) (V : Fin n → ℂ) :=
  -2*(pairs V).im - Real.cot (angle k) * ∑ i, ‖V i‖^2

theorem pairs_succ {n : ℕ} (V : Fin (n+1) → ℂ) :
    pairs V = conj (V 0) * ∑ i : Fin n, V i.succ + pairs (fun i : Fin n => V i.succ) := by
  rw [pairs,Fin.sum_univ_succ,Fin.sum_univ_succ,Finset.mul_sum]
  simp only [lt_self_iff_false,ite_false,Fin.succ_pos,ite_true,zero_add]
  unfold pairs
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp

theorem area_normalization {k n : ℕ} (hk : k = 3 ∨ k = 4) (V : Fin n → ℂ) :
    area k (List.ofFn V) = Real.sin (angle k) * signedForm k V := by
  induction n with
  | zero => simp [area,signedForm,pairs]
  | succ n ih =>
    rw [List.ofFn_succ,area,ih,List.sum_ofFn]
    unfold signedForm
    rw [pairs_succ,add_im,Fin.sum_univ_succ (f := fun i => ‖V i‖^2),Complex.sq_norm,
      Real.cot_eq_cos_div_sin]
    have h := sin_pos hk
    field_simp
    ring

end
end HeunSpectralTrees.Finite.Low
