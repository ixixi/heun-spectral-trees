module

public import HeunSpectralTrees.Finite.HighSchwarz
public import HeunSpectralTrees.Finite.LowPrimitive
public import HeunSpectralTrees.Finite.LowSingular

@[expose] public section

/-! # A uniform integrable bound up to the singular tip -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

variable {k : ℕ} {r : ℝ} {z : ℂ}

theorem core_norm (k : ℕ) (z : ℂ) : |1-Real.exp (k*z.re)| ≤ ‖core k z‖ := by
  have h := abs_norm_sub_norm_le (1:ℂ) (-exp (k*z))
  simpa [core,norm_exp,mul_re] using h

theorem core_ne (hk : 0 < k) (hx : z.re ≠ 0) : core k z ≠ 0 := by
  intro he
  have h := core_norm k z
  rw [he,norm_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact hx ((mul_eq_zero.mp (Real.exp_injective (h.symm.trans Real.exp_zero.symm))).resolve_left
    (by positivity))

theorem D_norm (hk : 0 < k) (hr : 0 < r) (hx : z.re ≠ 0) :
    ‖D k r z‖ = r*Real.exp z.re*‖core k z‖^(-(k:ℝ)⁻¹) := by
  have hh : D k r z = r*exp z*(core k z)^((-(k:ℝ)⁻¹:ℝ):ℂ) := by
    rw [D,cpow_def_of_ne_zero (core_ne hk hx),mul_assoc,← exp_add]
    simp [sub_eq_add_neg,div_eq_mul_inv]
  rw [hh,norm_mul,norm_mul,norm_exp,norm_cpow_real,norm_real,Real.norm_of_nonneg hr.le]

theorem D_tail (hk : 0 < k) (hr : 0 < r) (hx : z.re ≤ -1) :
    ‖D k r z‖ ≤ (r*(1/2:ℝ)^(-(k:ℝ)⁻¹))*Real.exp z.re := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : Real.exp (k*z.re) ≤ 1/2 := by
    rw [← neg_neg ((k:ℝ)*z.re),Real.exp_neg,← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.add_one_le_exp (-(k*z.re)),mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k)]
  have h₁ : 1/2 ≤ ‖core k z‖ := le_trans (by linarith : 1/2 ≤ 1-Real.exp (k*z.re))
    ((le_abs_self _).trans (core_norm k z))
  rw [D_norm hk hr (by linarith : z.re ≠ 0),mul_right_comm r (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by norm_num) h₁ (by simp)) hr.le) (by positivity)

theorem D_bot (hk : 0 < k) (hr : 0 < r) :
    Low.EndsAtZero (D k r) 0 (π/k) atBot := by
  intro ε he
  have h := Real.tendsto_exp_atBot.const_mul (r*(1/2:ℝ)^(-(k:ℝ)⁻¹))
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds he),eventually_le_atBot (-1:ℝ)] with x hx hx'
  intro y _
  have hh := D_tail (z := (x:ℂ)+y*I) hk hr (by simpa)
  simpa using hh.trans (show _ ≤ ε by simpa using hx.le)

theorem core_local (hk : 0 < k) (hx : -1 ≤ z.re) :
    Real.exp (-k)*|z.re| ≤ ‖core k z‖ := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply le_trans _ (core_norm k z)
  rcases le_total 0 z.re with h₁ | h₁
  · rw [abs_of_nonneg h₁]
    have h₂ : Real.exp (-(k:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
    exact le_trans (mul_le_of_le_one_left h₁ h₂) ((show z.re ≤ -(1-Real.exp (k*z.re))
      by linarith [Real.add_one_le_exp (k*z.re),mul_le_mul_of_nonneg_right h h₁]).trans
      (neg_le_abs _))
  rw [abs_of_nonpos h₁]
  have h₂ : Real.exp (-(k:ℝ)) ≤ Real.exp (k*z.re) :=
    Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k)])
  have h₃ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(k*z.re)))
    (Real.exp_pos (k*z.re)).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne'] at h₃
  refine le_trans (mul_le_mul h₂ (show -z.re ≤ -(k*z.re) by
    linarith [mul_le_mul_of_nonpos_right h h₁]) (by linarith) (by positivity)) ?_
  exact le_trans (by linarith) (le_abs_self _)

end
end HeunSpectralTrees.Finite.High.Strip
