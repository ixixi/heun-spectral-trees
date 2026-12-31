module
public import HeunSpectralTrees.LowRadial.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Moving a configuration into the open tube of strictly ordered arguments -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowRadial
open Complex Real Set Filter Topology

variable {k : ℕ} {Q : Fin (k+1) → ℂ}

def tube (k : ℕ) := {Q : Fin (k+1) → ℂ | ∀ i, gap Q i ∈ Ioo 0 π}

def regular (k : ℕ) (i : Fin (k+1)) : ℂ := ⟨0,i.val*(2*π/((k:ℝ)+1))⟩

def moveIn (ε : ℝ) (Q : Fin (k+1) → ℂ) := (1-(ε:ℂ)) • Q + (ε:ℂ) • regular k

theorem gap_regular (k : ℕ) (i : Fin (k+1)) : gap (regular k) i = 2*π/((k:ℝ)+1) := by
  rcases i.le_last.eq_or_lt with e|h
  · subst i
    unfold gap regular
    rw [Fin.last_add_one,ite_eq_left rfl]
    simp only [Fin.val_zero,Fin.val_last,Nat.cast_zero]
    field_simp
    ring
  · unfold gap regular
    rw [Fin.val_add_one_of_lt h,ite_eq_right h.ne]
    push_cast
    ring

theorem gap_move (ε : ℝ) (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    gap (moveIn ε Q) i = (1-ε)*gap Q i + ε*(2*π/((k:ℝ)+1)) := by
  rw [← gap_regular k i]
  simp only [gap,moveIn,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    add_im,mul_im,ofReal_re,ofReal_im,sub_im,sub_re,one_re,one_im]
  ring

theorem in_tube (hk : 3 ≤ k) {ε : ℝ} (he : ε ∈ Ioo (0:ℝ) 1) (hQ : Good Q) :
    moveIn ε Q ∈ tube k := by
  have hr : 0 < 2*π/((k:ℝ)+1) := by positivity
  have hs : 2*π/((k:ℝ)+1) < π := by
    rw [div_lt_iff₀ (by positivity : 0 < (k:ℝ)+1),mul_comm π]
    exact mul_lt_mul_of_pos_right (by linarith [show (3:ℝ) ≤ k by exact_mod_cast hk]) Real.pi_pos
  intro i
  rw [gap_move]
  obtain ⟨hi,hj⟩ := hQ.bounds i
  refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr he.2.le) hi) (mul_pos he.1 hr),?_⟩
  linarith only [mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr he.2.le),
    mul_lt_mul_of_pos_left hs he.1]

theorem tube_good (h : Q ∈ tube k) : Good Q := by
  have hb (i) := Ioo_subset_Icc_self (h i)
  refine ⟨hb,?_⟩
  intro i j he
  have hi (p q : Fin (k+1)) (hpq : p < q) : Complex.exp (Q p) ≠ Complex.exp (Q q) := by
    apply exp_ne_lift (strict_step hb (h p).1 hpq)
    exact (before_end hb (h q).1).trans_le (add_le_add_left (lifts_mono hb (Fin.zero_le p)) _)
  exact le_antisymm (le_of_not_gt fun hh => hi _ _ hh he.symm)
    (le_of_not_gt fun hh => hi _ _ hh he)

end HeunSpectralTrees.LowRadial
