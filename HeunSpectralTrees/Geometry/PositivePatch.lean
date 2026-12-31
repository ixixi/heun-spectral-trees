module

public import HeunSpectralTrees.Geometry.MovingSegment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normalized positive segment in the moving inner metric -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open MeasureTheory
variable {k m : ℕ} {H F : ℂ → ℂ} {b : ℂ} {M R : ℝ}

def initialIntegral (k m : ℕ) (H : ℂ → ℂ) (M : ℝ) (b : ℂ) :=
  ∫ x in (1:ℝ)..M, (innerRealForm k m x:ℂ)*H (b*x)

theorem initialIntegral_analytic (k m : ℕ) (hH : AnalyticAt ℂ H 0) (hM : 1 < M) :
    AnalyticAt ℂ (initialIntegral k m H M) 0 := by
  let x := fun s : ℝ => s*(M-1)+1
  have hx : Continuous x := by unfold x; fun_prop
  have hmap : MapsTo x (Icc 0 1) (Ici 1) := fun s hs =>
    le_add_of_nonneg_left (mul_nonneg hs.1 (sub_nonneg.mpr hM.le))
  have ha := compact_integral_analytic hH
    ((Complex.continuous_ofReal.comp hx).continuousOn (s := Icc 0 1))
    (Complex.continuous_ofReal.comp_continuousOn ((innerRealForm_continuous k m).1.comp
      hx.continuousOn hmap))
  have he : initialIntegral k m H M = fun b =>
      (↑(M-1):ℂ) * ∫ s in (0:ℝ)..1, (innerRealForm k m (x s):ℂ)*H (b*(x s:ℂ)) := by
    funext b
    let G := fun x : ℝ => (innerRealForm k m x:ℂ)*H (b*x)
    have h := intervalIntegral.smul_integral_comp_mul_right (fun x => G (x+1)) (a := 0) (b := 1) (M-1)
    rw [zero_mul,one_mul,intervalIntegral.integral_comp_add_right,zero_add,
      sub_add_cancel,Complex.real_smul] at h
    exact h.symm
  rw [he]
  exact analyticAt_const.mul ha

theorem initialIntegral_zero (k m : ℕ) (H : ℂ → ℂ) (M : ℝ) :
    initialIntegral k m H M 0 = H 0 * ↑(∫ t in (1:ℝ)..M, innerRealForm k m t) := by
  simp only [initialIntegral,zero_mul,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal]
  rw [mul_comm]

theorem positive_innerPatch (hM : 1 < M) (hR : M < R) : (M:ℂ) ∈ innerPatch R := by
  refine ⟨positive_innerSlit hM,?_⟩
  rwa [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hM)]

theorem initialIntegral_eq (hM : 1 < M) (hR : M < R)
    (ha : ∀ z ∈ ball (0:ℂ) R, AnalyticAt ℂ H (b*z))
    (hF : ∀ z ∈ innerPatch R, HasDerivAt F (perturbedForm k m H b z) z)
    (h₀ : Tendsto F (𝓝[innerSlit] 1) (𝓝 0)) :
    F M = initialIntegral k m H M b := by
  have h₁ : Tendsto Complex.ofReal (𝓝[>] 1) (𝓝[innerSlit] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Complex.ofReal_one] using
        (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    · filter_upwards [self_mem_nhdsWithin] with _ ht using positive_innerSlit ht
  have hc : ContinuousOn (innerRealForm k m) (Icc 1 M) :=
    (innerRealForm_continuous k m).1.mono Icc_subset_Ici_self
  have hv : ContinuousOn (fun x : ℝ => H (b*x)) (Icc 1 M) := by
    intro x hx
    have h : (x:ℂ) ∈ ball (0:ℂ) R := by
      rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans_le hx.1)]
      exact hx.2.trans_lt hR
    exact (ha _ h).continuousAt.comp_continuousWithinAt (f := fun t : ℝ => b*t)
      ((continuous_const.mul Complex.continuous_ofReal).continuousWithinAt)
  have hi := ((Complex.continuous_ofReal.comp_continuousOn hc).mul hv).intervalIntegrable_of_Icc
    (μ := volume) hM.le
  have hd (x) (hx : x ∈ Ioo 1 M) : HasDerivAt (fun r : ℝ => F r)
      ((innerRealForm k m x:ℂ)*H (b*x)) x := by
    rw [innerRealForm_eq _ _ hx.1.le]
    exact (hF _ (positive_innerPatch hx.1 (hx.2.trans hR))).comp_ofReal
  have ht := ((hF _ (positive_innerPatch hM hR)).comp_ofReal.continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := Iio M))
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hM hd hi (h₀.comp h₁) ht
  rw [sub_zero] at h₂
  exact h₂.symm

end HeunSpectralTrees.Geometry
