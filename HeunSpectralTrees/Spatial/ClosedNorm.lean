module

public import HeunSpectralTrees.Spatial.Sharp
public import HeunSpectralTrees.Spatial.Double

@[expose] public section

/-! # The exact dual norm with point evaluation at either zero length -/

namespace HeunSpectralTrees.Spatial
open Real Set Filter
noncomputable section

variable {x y a b m : ℝ}

theorem dual_of_modes (hu : HasSum (mode x y a b) m) :
    HasSum (dualTerm x y a b) m := by
  apply two_tails (dual_nonneg x y a b)
  · simp [dualTerm,penalty]
  · simp [dualTerm,penalty]
  have he (n : ℕ) : dualTerm x y a b (-(n+1)) + dualTerm x y a b (n+2) =
      mode x y a b n := by
    unfold dualTerm penalty mode coeff
    push_cast
    rw [show -((n:ℝ)+1)*(-((n:ℝ)+1)-1) = ((n:ℝ)+1)*((n:ℝ)+2) by ring,
      show ((n:ℝ)+2)*((n:ℝ)+2-1) = ((n:ℝ)+1)*((n:ℝ)+2) by ring]
    ring
  simp only [he]
  exact hu

theorem action_of_modes (hm : HasSum (dualTerm x y a b) m)
    {c : ℤ → ℂ} {E : ℝ} {z : ℂ} (hc : HasSum (fourierEnergy c) E)
    (hz : HasSum (action x y a b c) z) : ‖z‖ ≤ √m*√E := by
  unfold HasSum at hz
  refine le_of_tendsto hz.norm (Eventually.of_forall fun s => (norm_sum_le _ _).trans ?_)
  simp only [action_norm]
  refine (Real.sum_sqrt_mul_sqrt_le s (dual_nonneg x y a b) (energy_nonneg c)).trans ?_
  have hd := hm.summable.sum_le_tsum s (fun n _ => dual_nonneg x y a b n)
  have he := hc.summable.sum_le_tsum s (fun n _ => energy_nonneg c n)
  rw [hm.tsum_eq] at hd
  rw [hc.tsum_eq] at he
  exact mul_le_mul (Real.sqrt_le_sqrt hd) (Real.sqrt_le_sqrt he) (by positivity) (by positivity)

def leastNorm (x y a b L : ℝ) :=
  IsLeast {r : ℝ | 0 ≤ r ∧ ∀ (c : ℤ → ℂ) (E : ℝ) (z : ℂ), HasSum (fourierEnergy c) E →
    HasSum (action x y a b c) z → ‖z‖ ≤ r*√E} L

theorem exact_of_modes (hu : HasSum (mode x y a b) m) : leastNorm x y a b (√m) := by
  have hm := dual_of_modes hu
  refine ⟨⟨Real.sqrt_nonneg _,fun _ _ _ hc hz => action_of_modes hm hc hz⟩,?_⟩
  intro L hL
  have he := representing_energy x y a b
  have ha := representing_action x y a b
  have h := hL.2 (representing x y a b) m m
    (by rw [he]; exact hm) (by rw [ha]; exact Complex.hasSum_ofReal.mpr hm)
  have hn : 0 ≤ m := hm.nonneg (dual_nonneg x y a b)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] at h
  rcases hn.eq_or_lt with hz|hp
  · rw [← hz,Real.sqrt_zero]
    exact hL.1
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 hp)
  rw [Real.mul_self_sqrt hn]
  exact h

theorem exact_arc (hx : x ∈ Icc 0 1) :
    leastNorm x 0 1 0 (√(mean x)) := by
  apply exact_of_modes
  have he : mode x 0 1 0 = modeEnergy (2*π*x) := by
    funext n
    simp only [mode,response,Complex.ofReal_one,Complex.ofReal_zero,zero_mul,one_mul,sub_zero,
      neg_neg,neg_mul,wave_neg_sq,modeEnergy]
  rw [he]
  exact arc_sum (turn_range hx)

theorem exact_difference (x y : ℝ) : leastNorm x y 1 1 (√(diffEnergy x y)) :=
  exact_of_modes (((coeff_sum.summable.mul_left 8).of_norm_bounded
    (fun n => unit_mode_le x y n)).hasSum)

end
end HeunSpectralTrees.Spatial
