module

public import HeunSpectralTrees.Finite.LowPlaced

@[expose] public section

/-! # A frame with its fourth point on the positive real axis -/

namespace HeunSpectralTrees.Finite.Low.Five

open LowRadial LowContact LowContact.Motion.Broken Set
open scoped Real ComplexConjugate

noncomputable section

variable (b : Bool) (i : Label) (q : ListOfLogs)

theorem width_sum :
    width b i q 0 + width b i q 1 + width b i q 2 + width b i q 3 + width b i q 4 = 2 := by
  have h : ∀ (b : Bool) (i j l : Label), edge b i j = edge b i l → j = l := by decide +kernel
  let σ := Equiv.ofBijective (edge b i)
    (_root_.Finite.injective_iff_bijective.mp (fun j l => h b i j l))
  have he : ∑ j : Label, width b i q j = 2 := by
    unfold width
    rw [← Finset.sum_div,show (∑ j, LowRadial.gap q (edge b i j)) =
      ∑ j, LowRadial.gap q j from Equiv.sum_comp σ (LowRadial.gap q),gap_sum,
      mul_div_cancel_right₀ _ Real.pi_pos.ne']
  rw [show (Finset.univ : Finset Label) = {0,1,2,3,4} from by decide +kernel] at he
  simpa [Finset.sum_insert,add_assoc] using he

theorem behind {j : Label} {a : ℝ} (ha : Phase (site b i q (j+1)) a) :
    Phase (site b i q j) (a - width b i q j) := by
  have h := ha.div (site_step b i q j)
  rw [div_div_cancel₀ ha.1] at h
  exact h

theorem base_phase : Phase (site b i q 3) 0 := by
  rw [anchor]
  simpa only [turn_zero] using LowContact.phase_turn 0

theorem b_phase : Phase (site b i q 2) (-width b i q 2) := by
  simpa only [zero_sub] using behind b i q (j := 2) (base_phase b i q)

theorem x_phase : Phase (site b i q 1) (-(width b i q 2 + width b i q 1)) := by
  rw [show -(width b i q 2 + width b i q 1) = -width b i q 2 - width b i q 1 by ring]
  exact behind b i q (j := 1) (b_phase b i q)

theorem y_phase : Phase (site b i q 0)
    (-(width b i q 2 + width b i q 1 + width b i q 0)) := by
  rw [show -(width b i q 2 + width b i q 1 + width b i q 0) =
    -(width b i q 2 + width b i q 1) - width b i q 0 by ring]
  exact behind b i q (j := 0) (x_phase b i q)

theorem z_phase : Phase (site b i q 4) (width b i q 3) := by
  have h := site_step b i q 3
  rw [anchor,div_one] at h
  exact h

end
end HeunSpectralTrees.Finite.Low.Five
