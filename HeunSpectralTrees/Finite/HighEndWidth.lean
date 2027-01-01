module

public import HeunSpectralTrees.Finite.HighEndTime
public import HeunSpectralTrees.Finite.HighWidth

@[expose] public section

/-! # Two-sided error estimates for the angular coordinate -/

namespace HeunSpectralTrees.Finite.High.Sectors

open Real

noncomputable section

variable {k : ℕ}

private theorem relative_width {a b : Fin (k+1) → ℝ} {ε : ℝ}
    (ha : ∀ j, 0 < a j) (hb : ∀ j, a j ≤ b j) (he : 0 ≤ ε)
    (hd : ∀ j, b j-a j ≤ b j*ε) (j : Fin (k+1)) :
    |a j/(∑ i, a i)-b j/(∑ i, b i)| ≤ ε := by
  have hA := Finset.sum_pos (s := Finset.univ) (fun i _ => ha i) Finset.univ_nonempty
  have hB := Finset.sum_pos (s := Finset.univ) (fun i _ =>
    (ha i).trans_le (hb i)) Finset.univ_nonempty
  have hp : 0 ≤ a j/(∑ i, a i) := (div_pos (ha j) hA).le
  have hp' : a j/(∑ i, a i) ≤ 1 := (div_le_one hA).mpr
    (Finset.single_le_sum (f := a) (fun i _ => (ha i).le) (Finset.mem_univ _))
  have htot : 0 ≤ (∑ i, b i)-(∑ i, a i) :=
    sub_nonneg.mpr (Finset.sum_le_sum fun i _ => hb i)
  have htot' : (∑ i, b i)-(∑ i, a i) ≤ (∑ i, b i)*ε := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => hd i)
  have hl := (hd j).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := b) (fun i _ => ((ha i).trans_le (hb i)).le)
      (Finset.mem_univ _)) he)
  have hu := (mul_le_of_le_one_left htot hp').trans htot'
  rw [← mul_le_mul_iff_left₀ hB, ← abs_of_pos hB, ← abs_mul, abs_of_pos hB]
  have h : (a j/(∑ i, a i)-b j/(∑ i, b i))*(∑ i, b i) =
      a j/(∑ i, a i)*((∑ i, b i)-(∑ i, a i))-(b j-a j) := by
    field_simp
    ring
  rw [h,abs_le]
  constructor
  · linarith only [hl,mul_nonneg hp htot]
  · linarith only [hu,hb j]

variable (x : Sectors k)

theorem width_fade (j : Fin (k+1)) (t : ℝ) :
    |Phase.width x j t-x.r j/x.radiusSum| ≤ x.fade t := by
  rw [x.width_speed]
  exact relative_width (fun i => x.hρ i t) (fun i => (x.hρ' i t).le)
    (exp_pos _).le (fun i => x.speed_fade i t) j

theorem width_error (j : Fin (k+1)) (t : ℝ) :
    |Phase.width x j t-1/((k:ℝ)+1)| ≤ x.s t^k*x.K := by
  have hl (i : Fin (k+1)) : 1-x.u i t ≤ 1*(x.s t^k*x.K) := by
    rw [one_mul]
    have h1 := (x.speed_loss i t).trans (mul_le_of_le_one_right
      (mul_nonneg (pow_pos (x.hs t) _).le (pow_pos (one_div_pos.mpr (x.hr i)) _).le)
      (x.u_lt_one i t).le)
    exact h1.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun a => (1/x.r a)^k) (fun a _ => (pow_pos (one_div_pos.mpr (x.hr a)) _).le)
      (Finset.mem_univ i)) (pow_pos (x.hs t) _).le)
  have h := relative_width (b := fun _ => 1) (fun i => x.u_pos i t)
    (fun i => (x.u_lt_one i t).le) (mul_pos (pow_pos (x.hs t) _) x.K_pos).le hl j
  rw [Phase.width,p,meanSpeed,mul_div_cancel₀ _ x.hkR.ne']
  simpa [u] using h

end
end HeunSpectralTrees.Finite.High.Sectors
