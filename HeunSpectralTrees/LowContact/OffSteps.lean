module

public import HeunSpectralTrees.LowContact.OffBank

@[expose] public section

/-! # Comparing angular contributions of opposite ordered factors -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)} {s t a : ℝ}

def reach (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) := delta (tips Q i / tips Q j)

theorem Ahead.forward (ha : Ahead Q i j a) (hQ : Good Q) (ht : 0 < t) :
    bankAngle Q i j t = delta (t * (tips Q i / tips Q j)) := by
  rw [bank_deviation hQ ht ha.small,δ,mul_div_assoc]
  intro he
  rw [side_formula,mul_div_assoc,sub_eq_zero] at he
  have hn := (ha.direction.scale ht).im_neg (by linarith [ha.2.1]) (by linarith [ha.1])
  simp [← he] at hn

theorem Ahead.backward (ha : Ahead Q i j a) (hQ : Good Q) (ht : 0 < t) :
    bankAngle Q j i t = delta (t * (tips Q j / tips Q i)) := by
  have hm : |LowRadial.tilt Q j i| < π/2 := by
    rw [tilt_opposite Q ha.ne.symm,abs_neg]
    exact ha.small
  rw [bank_deviation hQ ht hm,δ,mul_div_assoc]
  intro he
  rw [side_formula,mul_div_assoc,sub_eq_zero] at he
  have hn := (ha.reverse.scale ht).im_pos ha.1 ha.2.1
  simp [← he] at hn

theorem Ahead.front (ha : Ahead Q i j a) :
    a-1 < reach Q i j ∧ reach Q i j < 0 := by
  have hh := ha.direction.delta_neg (by linarith [ha.2.1]) (by linarith [ha.1])
  exact ⟨by unfold reach; linarith,hh.2⟩

theorem Ahead.back (ha : Ahead Q i j a) : 0 < reach Q j i ∧ reach Q j i < 1-a :=
  ha.reverse.delta_pos ha.1 ha.2.1

theorem Ahead.reciprocity (ha : Ahead Q i j a) :
    reach Q j i - reach Q i j = 1-a := by
  have he := endpoint (ha.reverse.im_pos ha.1 ha.2.1)
  rw [ha.reverse.arg_eq (by linarith [ha.1]) ha.2.1.le,
    mul_div_cancel_left₀ _ pi_pos.ne',inv_div] at he
  exact he

theorem Ahead.front_steps (ha : Ahead Q i j a) (hQ : Good Q) (ht : t ∈ core) :
    bankAngle Q i j t ∈ Icc (reach Q i j) 0 := by
  rw [ha.forward hQ ht.1]
  have hh := ha.direction.im_neg (by linarith [ha.2.1]) (by linarith [ha.1])
  constructor
  · simpa [reach] using delta_dec hh ht.1.le ht.2.le
  simpa [delta_zero] using delta_dec hh le_rfl ht.1.le

theorem Ahead.back_steps (ha : Ahead Q i j a) (hQ : Good Q) (ht : t ∈ core) :
    bankAngle Q j i t ∈ Icc 0 (reach Q j i) := by
  rw [ha.backward hQ ht.1]
  have hh := ha.reverse.im_pos ha.1 ha.2.1
  constructor
  · simpa [delta_zero] using delta_inc hh le_rfl ht.1.le
  simpa [reach] using delta_inc hh ht.1.le ht.2.le

end Broken
end HeunSpectralTrees.LowContact.Motion
