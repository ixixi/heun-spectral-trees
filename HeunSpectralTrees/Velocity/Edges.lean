module
public import HeunSpectralTrees.Velocity.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two sectors immediately adjoining the distinguished seam. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Velocity

open Set Real

variable {n : ℕ} {w d : Fin (n+1) → ℝ}
variable (hw : ∀ i, 0 < w i) (hp : ∑ i, w i = 2*π) (he : ∑ i, d i*w i = 0)
include hw hp he

theorem speed_first {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    speed w d (w 0*y) = d 0*(w 0*y) := by
  have hz : w 0*y ∈ Icc (cut w 0) (cut w 0+w 0) := by
    rw [cut_zero,zero_add]
    exact ⟨mul_nonneg (hw _).le hy.1,mul_le_of_le_one_right (hw _).le hy.2⟩
  rw [speed_at hw hp he hz,cut_zero,cut_zero,sub_zero,zero_add]

theorem speed_last {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    speed w d (-w (Fin.last n)*y) = d (Fin.last n)*(-w (Fin.last n)*y) := by
  let i := Fin.last n
  have h₁ : cut w i+w i = 2*π := (cut_last w).trans hp
  have h₂ : cut (fun j => d j*w j) i + d i*w i = 0 := (cut_last _).trans he
  have hz : -w i*y + 2*π ∈ Icc (cut w i) (cut w i+w i) := by
    constructor
    · linarith only [h₁,mul_le_of_le_one_right (hw i).le hy.2]
    · linarith only [h₁,mul_nonneg (hw i).le hy.1]
  have h : Function.Periodic (speed w d) (2*π) := wrap_period _
  rw [← h (-w i*y),speed_at hw hp he hz]
  change cut (fun j => d j*w j) i + d i*(-w i*y + 2*π-cut w i) = d i*(-w i*y)
  rw [← h₁,eq_neg_of_add_eq_zero_left h₂]
  ring

end HeunSpectralTrees.Velocity
