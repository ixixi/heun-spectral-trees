module
public import HeunSpectralTrees.LowRadial.Directions
import Mathlib.Tactic.Ring

/-! # Cyclically starting at a positive ray -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowRadial
open Complex Real Set

variable {k : ℕ} {Q : Fin (k+1) → ℂ}

theorem cyclic_run {i j : Fin (k+1)} (h : i < j) (r : Fin (k+1)) :
    (i < i+1+r ∧ i+1+r ≤ j) ↔ r.val < j.val-i.val := by
  have hi := h.trans_le j.le_last
  simp only [Fin.lt_def,Fin.le_def,Fin.val_add (i+1) r,Fin.val_add_one_of_lt hi]
  by_cases e : i.val+1+r.val < k+1
  · rw [Nat.mod_eq_of_lt e]; omega
  · rw [Nat.mod_eq_sub_mod (not_lt.mp e),Nat.mod_eq_of_lt (by omega)]
    omega

/-- The first m labels lie on one ray and all others on the opposite ray. -/
def Rays (Q : Fin (k+1) → ℂ) (s : Fin (k+1)) (m : ℕ) (b : ℂ) :=
  ∀ r : Fin (k+1), Complex.exp (Q (s+r)) =
    b * (Real.exp (Q (s+r)).re:ℂ) * if r.val < m then 1 else -1

theorem vertex_rays (h : Vertex Q) :
    ∃ (s : Fin (k+1)) (m : ℕ) (b : ℂ), 1 ≤ m ∧ m ≤ k ∧ ‖b‖ = 1 ∧ Rays Q s m b := by
  obtain ⟨i,j,hij,he⟩ := h
  refine ⟨i+1,j.val-i.val,-Complex.exp ((Q 0).im*I),by omega,by omega,?_,?_⟩
  · rw [norm_neg,Complex.norm_exp_ofReal_mul_I]
  · intro r
    rw [vertex_exp hij he,if_congr (cyclic_run hij r) rfl rfl]
    split_ifs <;> ring

theorem radii_distinct (hQ : Good Q) {s : Fin (k+1)} {m : ℕ} {b : ℂ}
    (h : Rays Q s m b) {p q : Fin (k+1)} (hpq : (p.val < m) ↔ (q.val < m))
    (he : (Q (s+p)).re = (Q (s+q)).re) : p = q := by
  apply add_left_cancel (a := s)
  apply hQ.distinct
  change Complex.exp _ = Complex.exp _
  rw [h p,h q,if_congr hpq rfl rfl,he]

end HeunSpectralTrees.LowRadial
