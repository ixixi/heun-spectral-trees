module

public import HeunSpectralTrees.Finite.HighStrip

@[expose] public section

/-! # Exponential approach to the cylindrical end -/

namespace HeunSpectralTrees.Finite.High.Sectors

open Real Filter Topology Set

noncomputable section

variable {k : ℕ} (x : Sectors k)

def radiusSum := ∑ j, x.r j
def cylinder := x.radiusSum / k
def axial (t : ℝ) := x.s t*x.p t
def fade (t : ℝ) := exp (-(x.s t/x.radiusSum))

theorem radius_pos : 0 < x.radiusSum :=
  Finset.sum_pos (fun j _ => x.hr j) Finset.univ_nonempty

theorem cylinder_pos : 0 < x.cylinder := div_pos x.radius_pos x.hkR

theorem axial_sum (t : ℝ) : x.axial t = (∑ j, x.ρ j t)/(k:ℝ) := by
  rw [axial,p,meanSpeed,← Finset.sum_div,← mul_div_assoc,mul_div_cancel₀ _ (x.hs t).ne']

theorem axial_pos (t : ℝ) : 0 < x.axial t := mul_pos (x.hs t) (x.hp t)

theorem axial_lt (t : ℝ) : x.axial t < x.cylinder := by
  rw [x.axial_sum]
  exact div_lt_div_of_pos_right (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => x.hρ' i t)) x.hkR

theorem axial_mono : Monotone x.axial := by
  intro t y h
  rw [x.axial_sum,x.axial_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    (x.increasing i).monotone h) x.hkR.le

theorem speed_fade (j : Fin (k+1)) (t : ℝ) : x.r j-x.ρ j t ≤ x.r j*x.fade t := by
  let f := fun y => (x.r j-x.ρ j y)*exp (x.s y/x.r j)
  have hanti : Antitone f := by
    have hd : ∀ y, HasDerivAt f
        (x.axial y*exp (x.s y/x.r j)*(1-x.A j y-x.ρ j y/x.r j)) y := by
      intro y
      have h1 : HasDerivAt (x.ρ j) (x.A j y*x.axial y) y := x.dρ j y
      have h2 : HasDerivAt x.s (x.axial y) y := x.ds y
      convert (h1.const_sub (x.r j)).fun_mul (h2.div_const (x.r j)).exp using 1
      have := x.hr j
      field_simp
      ring
    exact antitone_of_hasDerivAt_nonpos hd fun y =>
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (x.axial_pos y) (exp_pos _)).le
        (sub_nonpos.mpr (x.speed_lower j y))
  have hb : Tendsto f atBot (𝓝 (x.r j)) := by
    simpa [f] using ((x.ρBot j).const_sub (x.r j)).mul (x.sBot.div_const (x.r j)).rexp
  have he : f t ≤ x.r j := ge_of_tendsto hb ((eventually_le_atBot t).mono fun _ h => hanti h)
  calc
    _ ≤ x.r j*exp (-(x.s t/x.r j)) := by
      rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
      exact he
    _ ≤ _ := by
      unfold fade
      apply mul_le_mul_of_nonneg_left _ (x.hr j).le
      apply exp_le_exp.mpr
      apply neg_le_neg
      exact div_le_div_of_nonneg_left (x.hs t).le (x.hr j)
        (Finset.single_le_sum (f := x.r) (fun i _ => (x.hr i).le) (Finset.mem_univ _))

theorem axial_fade (t : ℝ) : x.cylinder-x.axial t ≤ x.cylinder*x.fade t := by
  rw [x.axial_sum,cylinder,← sub_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ x.hkR.le
  rw [radiusSum,← Finset.sum_sub_distrib,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => x.speed_fade i t)

end
end HeunSpectralTrees.Finite.High.Sectors
