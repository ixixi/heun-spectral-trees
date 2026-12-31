module

public import HeunSpectralTrees.WidthClosure.Perturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Imaginary part of a perturbed real polynomial vector field -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Metric Complex

variable {k : ℕ} {z e : ℂ} {δ : ℝ}

theorem imag_power (hz : ‖z‖ ≤ 2) (m : ℕ) :
    |(z ^ m).im| ≤ (m:ℝ)*2^m * |z.im| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,mul_im,Nat.cast_succ,pow_succ]
    have ha : |(z^m).re| ≤ 2^m := by
      exact (abs_re_le_norm (z^m)).trans ((norm_pow z m).trans_le (pow_le_pow_left₀ (norm_nonneg z) hz m))
    have hb := (abs_re_le_norm z).trans hz
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      (mul_le_mul ih hb (abs_nonneg _) (by positivity))).trans ?_
    linarith [show 0 ≤ 2^m*|z.im| by positivity]

theorem drift_im (hk : 2 ≤ k) (hz : ‖z‖ ≤ 2) (he : ‖e‖ ≤ δ) :
    |(drift k z e).im| ≤ (2:ℝ)^k*|z.im| + 2^k*δ := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hp : 0 < (k:ℝ) := by linarith
  have hδ := (norm_nonneg _).trans he
  have hu : |(z^k*e).im| ≤ 2^k*δ := by
    refine (abs_im_le_norm _).trans ?_
    rw [norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) he (norm_nonneg _) (by positivity)
  rw [drift,← Complex.ofReal_natCast,Complex.div_ofReal_im,abs_div,abs_of_pos hp,
    div_le_iff₀ hp,add_im,sub_im,one_im,zero_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith [imag_power hz k,mul_le_mul_of_nonneg_right hk' (show 0 ≤ 2^k*δ by positivity)]

theorem small_drift (hk : 2 ≤ k) :
    ∃ η > (0:ℝ), ∀ z e : ℂ, |z.im| ≤ η → ‖e‖ ≤ η →
      (z.re = -(1/2) → 0 < (drift k z e).re) ∧
      (z.re = 3/2 → (drift k z e).re < 0) := by
  let F (x : ℝ) (p : ℝ × ℂ) := (drift k ((x:ℂ) + p.1*I) p.2).re
  have hc (x) : Continuous (F x) := by unfold F drift;fun_prop
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have he (x) : F x 0 = (1-x^k)/(k:ℝ) := by
    unfold F drift
    simp [← Complex.ofReal_natCast,← Complex.ofReal_pow]
  have hl : 0 < F (-(1/2)) 0 := by
    rw [he]
    apply div_pos _ hk'
    have h' : |(-(1/2:ℝ))^k| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg _) (by norm_num) (by omega)
    exact sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) h')
  have hu : F (3/2) 0 < 0 := by
    rw [he]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (one_lt_pow₀ (by norm_num) (by omega))) hk'
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    ((hc _).continuousAt.eventually (lt_mem_nhds hl))
    ((hc _).continuousAt.eventually (gt_mem_nhds hu)))
  refine ⟨r/2,half_pos hr,fun z e hz he' => ?_⟩
  have hm : (z.im,e) ∈ ball (0 : ℝ × ℂ) r := by
    rw [mem_ball_zero_iff,Prod.norm_def,Real.norm_eq_abs]
    exact lt_of_le_of_lt (max_le hz he') (half_lt_self hr)
  have h' := h hm
  change 0 < F (-(1/2)) (z.im,e) ∧ F (3/2) (z.im,e) < 0 at h'
  unfold F at h'
  constructor
  · intro hx
    simpa only [← hx,Complex.re_add_im] using h'.1
  · intro hx
    simpa only [← hx,Complex.re_add_im] using h'.2

end HeunSpectralTrees.WidthClosure
