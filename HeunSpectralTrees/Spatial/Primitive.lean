module

public import HeunSpectralTrees.Spatial.Tails
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! # A rational comparison primitive for the unrestricted row

Use the chord for the reciprocal on the first interval. Above 1 an
arctangent with rational scale parameters suffices. The lower bound
on its value at 1 follows from sin t ≤ t.
-/

namespace HeunSpectralTrees.Spatial

open Set MeasureTheory
open HeunSpectralTrees.Finite.High

noncomputable section

variable {k : ℕ} {w : ℝ}

theorem tent_unit (hk : 5 ≤ k) (hw : 1 ≤ w) : tent k w ≤ 1 := by
  have h₀ : 0 ≤ invN k := (range_order hk).1.le
  have h₁ : tailScale k w ≤ tailScale k 1 := by
    unfold tailScale
    nlinarith
  rw [tent_right hk hw]
  exact (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ P k by unfold P; positivity)).trans
    (by linarith [tent_delta hk 1])

def innerMajor (w : ℝ) := 10/23*w - (10/23-40/127)*w^2

def innerPrim (w : ℝ) := 5/23*w^2 - (10/23-40/127)/3*w^3

def outerMajor (w : ℝ) :=
  (783/1000)*(407/1000)/(1+((407/1000)*(w-1/4))^2)

def outerPrim (w : ℝ) := 783/1000 * Real.arctan (407/1000*(w-1/4))

theorem innerMajor_bound (hk : 5 ≤ k) (hw : w ∈ Icc 0 1) :
    density k (7/8) w ≤ innerMajor w := by
  have hq : B+7/8*w ≤ qStar k (7/8) w := by
    unfold qStar
    rw [tent_left hk hw.2, min_eq_left hw.2]
    unfold J
    nlinarith [sq_nonneg w]
  have hq₀ : 0 < B+7/8*w := by unfold B; linarith [hw.1]
  unfold density
  rw [tent_left hk hw.2]
  refine (div_le_div_of_nonneg_left hw.1 hq₀ hq).trans ?_
  rw [div_le_iff₀ hq₀]
  unfold B innerMajor
  linarith only [mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hw.2)]

theorem outerMajor_bound (hk : 5 ≤ k) (hw : 1 ≤ w) :
    density k (7/8) w ≤ outerMajor w := by
  have hw₀ : 0 ≤ w := by linarith
  have ht := tent_unit hk hw
  have hq := qStar_pos k (by norm_num : (0:ℝ) ≤ 7/8) hw₀
  unfold density outerMajor
  refine (div_le_div_of_nonneg_right ht hq.le).trans ?_
  rw [div_le_div_iff₀ hq (by positivity)]
  unfold qStar B J
  rw [min_eq_right hw]
  linarith only [sq_nonneg (w-1/4), mul_nonneg hw₀ (sub_nonneg.mpr ht)]

theorem inner_deriv (w : ℝ) : HasDerivAt innerPrim (innerMajor w) w := by
  have h := hasDerivAt_id' w
  convert (((h.pow 2).const_mul (5/23)).sub
    ((h.pow 3).const_mul ((10/23-40/127)/3))) using 1 <;> try rfl
  unfold innerMajor
  ring

theorem outer_deriv (w : ℝ) : HasDerivAt outerPrim (outerMajor w) w := by
  have h := ((hasDerivAt_id' w).sub_const (1/4)).const_mul (407/1000)
  convert ((Real.hasDerivAt_arctan _).comp w h).const_mul (783/1000) using 1 <;> try rfl
  unfold outerMajor
  ring

theorem outer_at_one : (783/1000:ℝ)*(29/100) ≤ outerPrim 1 := by
  let a : ℝ := 407/1000*(1-1/4)
  have ha : 0 ≤ a := by unfold a; norm_num
  have hs : Real.sqrt (1+a^2) ≤ 21/20 := by
    rw [Real.sqrt_le_iff]
    unfold a
    norm_num
  have h := Real.sin_le (Real.arctan_nonneg.mpr ha)
  rw [Real.sin_arctan] at h
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 783/1000)
  refine le_trans ?_ h
  rw [le_div_iff₀ (by positivity)]
  unfold a at hs ⊢
  linarith

theorem total_tail (hk : 5 ≤ k) : tail k (7/8) 0 ≤ 11885/10000 := by
  have he : (0:ℝ) ≤ 7/8 := by norm_num
  have h₀ : (0:ℝ) ≤ 1 := by norm_num
  have h₁ : (1:ℝ) ≤ (k:ℝ)+1 := by simp
  have hi : IntervalIntegrable innerMajor volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold innerMajor
    fun_prop
  have ho : IntervalIntegrable outerMajor volume 1 ((k:ℝ)+1) := by
    apply Continuous.intervalIntegrable
    unfold outerMajor
    fun_prop (disch := intros; positivity)
  have hi' := intervalIntegral.integral_mono_on h₀ (density_integrable k he le_rfl h₀) hi
    (fun _ hw => innerMajor_bound hk hw)
  have ho' := intervalIntegral.integral_mono_on h₁
    (density_integrable k he h₀ (by positivity)) ho (fun _ hw => outerMajor_bound hk hw.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => inner_deriv w) hi] at hi'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => outer_deriv w) ho] at ho'
  have hπ := (Real.arctan_lt_pi_div_two (407/1000*((k:ℝ)+1-1/4))).trans
    (div_lt_div_of_pos_right Real.pi_lt_d4 (by norm_num))
  have h := outer_at_one
  rw [← tail_split k he le_rfl h₀]
  unfold tail
  unfold innerPrim at hi'
  unfold outerPrim at ho' h
  linarith only [hi',ho',hπ,h]

end
end HeunSpectralTrees.Spatial
