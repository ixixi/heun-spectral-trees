module
public import HeunSpectralTrees.LowRadial.Vertex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positions and directions at a vertex of the gap polytope -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowRadial
open Complex Real Set

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)}

theorem vertex_lifts (h : i < j)
    (he : ∀ r, gap Q r = if r = i ∨ r = j then π else 0) (p : Fin (k+1)) :
    (Q p).im = (Q 0).im + if p ≤ i then 0 else if p ≤ j then π else 2*π := by
  induction p using Fin.induction with
  | zero => simp
  | succ p ih =>
    have hs := he p.castSucc
    have h₁ : p.castSucc+1 = p.succ := by
      apply Fin.ext
      rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last _)]
      rfl
    unfold gap at hs
    rw [h₁,ite_eq_right (Fin.castSucc_lt_last _).ne,add_zero] at hs
    have hi : (p.succ ≤ i) ↔ p.castSucc < i := by
      simp only [Fin.le_def,Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
      omega
    have hj : (p.succ ≤ j) ↔ p.castSucc < j := by
      simp only [Fin.le_def,Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
      omega
    rw [if_congr hi rfl rfl,if_congr hj rfl rfl]
    split_ifs at ih hs ⊢ <;> first | omega | linarith only [hs,ih]

theorem vertex_exp (h : i < j)
    (he : ∀ r, gap Q r = if r = i ∨ r = j then π else 0) (p : Fin (k+1)) :
    Complex.exp (Q p) = Complex.exp ((Q 0).im*I) * (Real.exp (Q p).re:ℂ) *
      (if i < p ∧ p ≤ j then -1 else 1) := by
  let x := ((Q p).re:ℂ) + ((Q 0).im:ℂ)*I
  have e : Complex.exp x = Complex.exp ((Q 0).im*I) * (Real.exp (Q p).re:ℂ) := by
    unfold x
    rw [Complex.exp_add,Complex.ofReal_exp,mul_comm]
  rw [← e]
  have hl := vertex_lifts h he p
  by_cases hi : p ≤ i
  · rw [ite_eq_left hi,add_zero] at hl
    have ex : Q p = x := by unfold x; rw [← hl]; exact (Complex.re_add_im _).symm
    rw [ite_eq_right (fun hh => (not_lt_of_ge hi) hh.1),mul_one]
    exact congrArg Complex.exp ex
  by_cases hj : p ≤ j
  · rw [ite_eq_right hi,ite_eq_left hj] at hl
    have ex : Q p = x+π*I := by
      apply Complex.ext <;> simp [x,hl]
    rw [ite_eq_left (And.intro (not_le.mp hi) hj),mul_neg_one]
    exact (congrArg Complex.exp ex).trans (Complex.exp_add_pi_mul_I _)
  · rw [ite_eq_right hi,ite_eq_right hj] at hl
    have ex : Q p = x+2*π*I := by
      apply Complex.ext <;> simp [x,hl]
    rw [ite_eq_right (fun hh => hj hh.2),mul_one]
    exact (congrArg Complex.exp ex).trans (Complex.exp_periodic _)

end HeunSpectralTrees.LowRadial
