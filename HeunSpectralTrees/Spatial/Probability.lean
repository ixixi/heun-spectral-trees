module

public import HeunSpectralTrees.Spatial.SectorMixture

@[expose] public section

/-! # Probability density of the unscaled sector cutoff -/

namespace HeunSpectralTrees.Spatial
open Set MeasureTheory Filter Topology
open HeunSpectralTrees.Finite.High
noncomputable section

variable {k : ℕ} (x : Sectors k) (j : Fin (k+1))

def decline (t : ℝ) := (k:ℝ)*(1-x.A j t)*x.A j t*x.p t/x.u j t
def cutoffDensity (t : ℝ) := quantile x.mass t * (decline x j t / x.m j)

theorem decline_eq (t : ℝ) : HasDerivAt (x.A j) (-decline x j t) t := by
  convert Phase.dA x j t using 1 <;> unfold decline <;> ring

theorem decline_nonneg (t : ℝ) : 0 ≤ decline x j t := by
  have ha := x.hA j t
  have hu := x.u_pos j t
  have hp := x.hp t
  have h' := sub_pos.mpr (x.hA' j t)
  unfold decline
  positivity

theorem decline_tail :
    Integrable (decline x j) ∧ ∀ t, (∫ y in Ici t, decline x j y) = x.A j t := by
  have hd' (t : ℝ) : HasDerivAt (fun y => -x.A j y) (decline x j t) t := by
    simpa only [neg_neg] using! (decline_eq x j t).neg
  have hi := (nonneg_primitive hd' (decline_nonneg x j) (x.A_bot j).neg (x.A_top j).neg).1
  refine ⟨hi,fun t => ?_⟩
  rw [integral_Ici_eq_integral_Ioi,integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun y _ => hd' y) hi.integrableOn (x.A_top j).neg]
  simp

theorem cutoff_probability :
    (∀ t, 0 ≤ cutoffDensity x j t) ∧ Integrable (cutoffDensity x j) ∧
    (∫ t, cutoffDensity x j t) = 1 := by
  have hf : Integrable (baseMass x.mass) := x.mass.integrable_h.div_const _
  have he : (∫ t, cutoffDensity x j t) = 1 := by
    have hm := prefix_fubini hf ((decline_tail x j).1.div_const (x.m j))
    simp only [baseMass_integral,integral_div,(decline_tail x j).2] at hm
    unfold cutoffDensity
    rw [← hm]
    have hi (t : ℝ) : baseMass x.mass t * (x.A j t / x.m j) =
        x.weight j t / ((k:ℝ)+1) := by unfold baseMass Sectors.weight; ring
    simp only [hi]
    rw [integral_div,x.weight_mass,div_self (by positivity)]
  refine ⟨fun t => mul_nonneg (quantile_pos x.mass t).le
    (div_nonneg (decline_nonneg x j t) (x.m_pos j).le),?_,he⟩
  by_contra h
  rw [integral_undef h] at he
  exact zero_ne_one he

theorem weight_mixture (t : ℝ) :
    x.weight j t = ∫ y, (x.mass.h t * spike (quantile x.mass) y t) * cutoffDensity x j y := by
  have hi (y : ℝ) : (x.mass.h t * spike (quantile x.mass) y t) * cutoffDensity x j y =
      (Ici t).indicator (fun y => x.mass.h t * decline x j y / x.m j) y := by
    by_cases h : t ≤ y
    · simp only [spike,indicator_of_mem (show t ∈ Iic y from h),
        indicator_of_mem (show y ∈ Ici t from h),cutoffDensity]
      have hn := (quantile_pos x.mass y).ne'
      field_simp
    simp [spike,show t ∉ Iic y from h,show y ∉ Ici t from h]
  simp only [hi]
  rw [integral_indicator measurableSet_Ici,integral_div,integral_const_mul,(decline_tail x j).2]
  rfl

end
end HeunSpectralTrees.Spatial
