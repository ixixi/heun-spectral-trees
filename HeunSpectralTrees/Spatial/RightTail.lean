module

public import HeunSpectralTrees.Spatial.Cutoffs

@[expose] public section

/-! # Normalizing the tail on the descending branch of the tent

The substitution w = N − (N−v)t makes the numerator of the normalized
integral independent of v. Its denominator is monotone in v.
-/

namespace HeunSpectralTrees.Spatial

open Set MeasureTheory
open HeunSpectralTrees.Finite.High

noncomputable section

variable {k : ℕ} {e x y t : ℝ}

theorem qStar_mono (hk : 5 ≤ k) (e : ℝ) (hx : 1 ≤ x) (hy : x ≤ y) :
    qStar k e x ≤ qStar k e y := by
  have hi : 0 ≤ invN k := (range_order hk).1.le
  have hd : tailScale k y ≤ tailScale k x := by unfold tailScale; nlinarith
  have ht : tent k y ≤ tent k x := by
    rw [tent_right hk hx, tent_right hk (hx.trans hy)]
    exact mul_le_mul_of_nonneg_left hd (by unfold P; positivity)
  have h₀ : 0 ≤ x := by linarith
  have h₁ : 0 ≤ x-tent k x/2 := by linarith [show tent k x ≤ x from min_le_left _ _]
  have h₂ : x-tent k x/2 ≤ y-tent k y/2 := by linarith
  unfold qStar
  rw [min_eq_right hx,min_eq_right (hx.trans hy)]
  have hJ : 0 ≤ J := by unfold J; norm_num
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul hy h₂ h₁ (h₀.trans hy)) hJ]

def ray (k : ℕ) (x t : ℝ) := (k:ℝ)+1 - ((k:ℝ)+1-x)*t

def rayDensity (k : ℕ) (e x t : ℝ) :=
  P k*((k:ℝ)+1)*t / qStar k e (ray k x t)

theorem ray_range (hx : x ≤ (k:ℝ)+1) (ht : t ∈ Icc 0 1) :
    ray k x t ∈ Icc x ((k:ℝ)+1) := by
  unfold ray
  exact ⟨by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hx) ht.2],
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr hx) ht.1)⟩

theorem ray_integrable (he : 0 ≤ e) (hx : x ∈ Ico 1 ((k:ℝ)+1)) :
    IntervalIntegrable (rayDensity k e x) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  unfold rayDensity
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  apply ContinuousOn.div
  · fun_prop
  · unfold qStar tent tailScale ray
    fun_prop
  · intro t ht
    exact (qStar_pos k he (le_trans (by linarith [hx.1]) (ray_range hx.2.le ht).1)).ne'

theorem ray_eq (hk : 5 ≤ k) (hx : x ∈ Ico 1 ((k:ℝ)+1)) (ht : t ∈ Icc 0 1) :
    (((k:ℝ)+1-x)*density k e (ray k x t)) / tailScale k x ^ 2 =
    rayDensity k e x t := by
  have h₀ := hx.1.trans (ray_range hx.2.le ht).1
  have hs := scale_pos hx.2
  have hd : tailScale k (ray k x t) = tailScale k x * t := by
    unfold tailScale ray invN
    field_simp
    ring
  have h₁ : (k:ℝ)+1-x = ((k:ℝ)+1)*tailScale k x := by
    unfold tailScale invN
    field_simp
  unfold density rayDensity
  rw [tent_right hk h₀,hd,h₁]
  field_simp

theorem normalized_eq (hk : 5 ≤ k) (e : ℝ) (hx : x ∈ Ico 1 ((k:ℝ)+1)) :
    normalized k e x = ∫ t in (0:ℝ)..1, rayDensity k e x t := by
  have heq := intervalIntegral.smul_integral_comp_sub_mul (density k e)
    (a := (0:ℝ)) (b := 1) ((k:ℝ)+1-x) ((k:ℝ)+1)
  rw [smul_eq_mul,mul_one,mul_zero,sub_zero,sub_sub_cancel] at heq
  unfold normalized tail
  rw [← heq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact fun _ ht => ray_eq hk hx ht

theorem normalized_mono (hk : 5 ≤ k) (he : 0 ≤ e)
    (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y < (k:ℝ)+1) :
    normalized k e y ≤ normalized k e x := by
  have h₁ : x ∈ Ico 1 ((k:ℝ)+1) := ⟨hx,hxy.trans_lt hy⟩
  have h₂ : y ∈ Ico 1 ((k:ℝ)+1) := ⟨hx.trans hxy,hy⟩
  rw [normalized_eq hk e h₁, normalized_eq hk e h₂]
  apply intervalIntegral.integral_mono_on (by norm_num) (ray_integrable he h₂)
    (ray_integrable he h₁)
  intro t ht
  have hz := hx.trans (ray_range h₁.2.le ht).1
  have ht₀ := ht.1
  apply div_le_div_of_nonneg_left (by unfold P; positivity)
    (qStar_pos k he (by linarith : 0 ≤ ray k x t))
  exact qStar_mono hk e hz (by unfold ray; nlinarith)

theorem normalized_cap (hk : 5 ≤ k) (he : 0 ≤ e) (hx : x ∈ Ico 1 ((k:ℝ)+1)) :
    normalized k e x ≤ P k*((k:ℝ)+1)/(2*qStar k e x) := by
  have hq := qStar_pos k he (show 0 ≤ x by linarith [hx.1])
  let c := P k*((k:ℝ)+1)/qStar k e x
  have hc : IntervalIntegrable (fun t => c*t) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [normalized_eq hk e hx]
  refine (intervalIntegral.integral_mono_on (by norm_num) (ray_integrable he hx) hc ?_).trans ?_
  · intro t ht
    have ht₀ := ht.1
    unfold c rayDensity
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by unfold P; positivity) hq
      (qStar_mono hk e hx.1 (ray_range hx.2.le ht).1)
  · have hd (t : ℝ) : HasDerivAt (fun w : ℝ => c/2*w^2) (c*t) t := by
      convert ((hasDerivAt_id' t).pow 2).const_mul (c/2) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hc]
    unfold c
    field_simp
    norm_num

end
end HeunSpectralTrees.Spatial
