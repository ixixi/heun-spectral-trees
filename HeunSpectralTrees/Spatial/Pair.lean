module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Comparison of two nonnegative weighted averages -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Spatial

/-- Polarization for two vectors with squared norms L, M and squared distance D. -/
def pair (a b L M D : ℝ) : ℝ := (a-b)*(a*L-b*M) + a*b*D

def pairBound : ℝ := 2325/1000

variable {a b L M D U : ℝ}

theorem pair_swap (a b L M D : ℝ) : pair b a M L D = pair a b L M D := by
  unfold pair
  ring

theorem pair_ordered (hb : 0 ≤ b) (hab : b ≤ a) (hL : L ≤ 2) (hM : 0 ≤ M)
    (hd : D ≤ pairBound) : pair a b L M D ≤ pairBound * a^2 := by
  have ha := hb.trans hab
  have e₁ := mul_le_mul_of_nonneg_left hL ha
  have e₂ := mul_nonneg hb hM
  have e₃ : a*L-b*M ≤ a*pairBound := by unfold pairBound; linarith
  have e₄ := mul_le_mul_of_nonneg_left e₃ (sub_nonneg.mpr hab)
  have e₅ := mul_le_mul_of_nonneg_left hd (mul_nonneg ha hb)
  unfold pair
  linarith

theorem pair_le (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ U) (hb' : b ≤ U)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hL' : L ≤ 2) (hM' : M ≤ 2)
    (hd : D ≤ pairBound) : pair a b L M D ≤ pairBound * U^2 := by
  have hn : 0 ≤ pairBound := by unfold pairBound; norm_num
  rcases le_total b a with hab|hab
  · exact (pair_ordered hb hab hL' hM hd).trans
      (mul_le_mul_of_nonneg_left (by nlinarith) hn)
  · rw [← pair_swap]
    exact (pair_ordered ha hab hM' hL hd).trans
      (mul_le_mul_of_nonneg_left (by nlinarith) hn)

theorem norm_le {w : ℝ} (hu : 0 ≤ U)
    (hw : w^2 ≤ pairBound * U^2) : w ≤ 1526/1000*U := by
  unfold pairBound at hw
  nlinarith [sq_nonneg U]

/-- The quadratic contribution without the shifts. -/
def core (A a b : ℝ) := A*(a-b)^2 + pairBound*a*b

theorem core_swap (A a b : ℝ) : core A b a = core A a b := by unfold core; ring

theorem core_increase {X A : ℝ} (h : X ≤ A) (a b : ℝ) : core X a b ≤ core A a b :=
  add_le_add_left (mul_le_mul_of_nonneg_right h (sq_nonneg _)) _

theorem pair_shift_ordered {X S T : ℝ} (hb : 0 ≤ b) (hab : b ≤ a)
    (hL : L ≤ X + S) (hM : X ≤ M) (hs : 0 ≤ S) (ht : 0 ≤ T)
    (hd : D ≤ pairBound) :
    pair a b L M D ≤ core X a b + a^2*S + b^2*T := by
  have ha := hb.trans hab
  have h₀ := sub_le_sub (mul_le_mul_of_nonneg_left hL ha) (mul_le_mul_of_nonneg_left hM hb)
  have h₁ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hab)
  have h₂ := mul_le_mul_of_nonneg_left hd (mul_nonneg ha hb)
  have h₃ := mul_nonneg (mul_nonneg ha hb) hs
  have h₄ := mul_nonneg (sq_nonneg b) ht
  unfold pair core
  linarith

theorem pair_shift {X A S T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hL : X ≤ L) (hM : X ≤ M) (hL' : L ≤ X + S) (hM' : M ≤ X + T)
    (hA : X ≤ A) (hd : D ≤ pairBound) :
    pair a b L M D ≤ core A a b + a^2*S + b^2*T := by
  have hs : 0 ≤ S := by linarith
  have ht : 0 ≤ T := by linarith
  have hx := core_increase hA a b
  rcases le_total b a with hab|hab
  · linarith [pair_shift_ordered hb hab hL' hM hs ht hd]
  · have h := pair_shift_ordered ha hab hM' hL ht hs hd
    rw [pair_swap, core_swap] at h
    linarith

/-- Ordered cutoff algebra. The second coefficient may be negative. -/
theorem cutoff_identity (A q X Y : ℝ) :
    A*(X-q^2*Y) + core A q 1 * Y =
      A*X + (A + (pairBound-2*A)*q)*Y := by
  unfold core
  ring

end HeunSpectralTrees.Spatial
