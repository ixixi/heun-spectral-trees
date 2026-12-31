module
public import HeunSpectralTrees.Phase.Quadrature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Check once that the rounded real and imaginary components enclose the exact truncations. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase.Grid
open Real Complex

def scale : ℕ := 1000000000

def rounded (u v : ℤ) := decide (v*D ≤ u*scale ∧ u*scale ≤ (v+1)*D)

def roundedPair (u v : ℤ × ℤ) := rounded u.1 v.1 && rounded u.2 v.2

theorem comp_le {u v : ℤ} (h : rounded u v = true) :
    |(u:ℝ)/D - (v:ℝ)/scale| ≤ 1/(scale:ℝ) := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hd : 0 < (D:ℝ) := by exact_mod_cast D_pos
  unfold rounded at h
  obtain ⟨h₀,h₁⟩ := of_decide_eq_true h
  have e₀ : (v:ℝ)*D ≤ (u:ℝ)*scale := by exact_mod_cast h₀
  have e₁ : (u:ℝ)*scale ≤ ((v:ℝ)+1)*D := by exact_mod_cast h₁
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_div_iff₀ hs hd).mpr e₀)),sub_le_iff_le_add,
    ← add_div,div_le_div_iff₀ hd hs,add_comm (1:ℝ)]
  exact e₁

theorem rounded_le {u v : ℤ × ℤ} (h : roundedPair u v = true) :
    ‖embed u/(D:ℂ) - embed v/(scale:ℂ)‖ ≤ 2/10^9 := by
  rw [roundedPair,Bool.and_eq_true] at h
  have e : embed u/(D:ℂ) - embed v/(scale:ℂ) =
      (((u.1:ℝ)/D - (v.1:ℝ)/scale:ℝ):ℂ) +
      (((u.2:ℝ)/D - (v.2:ℝ)/scale:ℝ):ℂ)*I := by
    unfold embed
    push_cast
    ring
  rw [e]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_real,norm_real,norm_I,mul_one,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (comp_le h.1) (comp_le h.2)).trans (by norm_num [scale])

theorem rounded_X {i : ℕ} {v : ℤ × ℤ} (hi : i ≤ 600) (h : roundedPair (X i) v = true) :
    ‖B₀ (frac i)-embed v/(scale:ℂ)‖ ≤ 3/10^8 :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (X_le hi) (rounded_le h)).trans (by norm_num))

theorem rounded_Y {i : ℕ} {v : ℤ × ℤ} (hi : i ≤ 600) (h : roundedPair (Y i) v = true) :
    ‖B₁ (frac i)-embed v/(scale:ℂ)‖ ≤ 3/10^8 :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (Y_le hi) (rounded_le h)).trans (by norm_num))

end HeunSpectralTrees.Phase.Grid
