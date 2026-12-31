module

public import HeunSpectralTrees.Main.ConvergentBranch
public import HeunSpectralTrees.Periods.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The outward branch in the inverse coordinate -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology Metric Bornology Set
open scoped Real
variable {k : ℕ} (A : Operator k)

theorem branchValue_zero : A.branchValue 0 = 1 := by
  rw [branchValue,← Periods.radialProduct_inv]
  have h := (Periods.rootFactor_product A.pos A.monic).self_of_nhds
  rw [← h,Periods.rootFactor,Periods.eval_zero_reverse A.monic,Complex.one_cpow,inv_one]

theorem branchValue_pow (z : ℂ) :
    A.branchValue z ^ k = ((A.Q k).reverse.eval z)⁻¹ := by
  rw [branchValue,← Periods.radialProduct_inv,inv_pow,Periods.radialProduct_pow A.pos,
    ← (IsAlgClosed.splits (A.Q k)).eq_prod_roots_of_monic A.monic]

theorem branchValue_analytic : AnalyticAt ℂ A.branchValue 0 := by
  have h := (Periods.rootRegion_near_zero k A.monic).self_of_nhds
  have ha := (Periods.rootFactor_analytic k h.1).inv (h.nonzero A.pos)
  apply ha.congr
  filter_upwards [Periods.rootFactor_product A.pos A.monic] with z hz
  simp only [Pi.inv_apply,hz,Periods.radialProduct_inv,branchValue]

theorem branchValue_uniform (B : ℝ) :
    ∀ᶠ t in cobounded ℂ, ∀ w : ℂ, ‖w‖ ≤ B →
      AnalyticAt ℂ A.branchValue (w/t) ∧ ‖A.branchValue (w/t) - 1‖ < 1/2 := by
  have h : ∀ᶠ z in 𝓝 (0:ℂ), AnalyticAt ℂ A.branchValue z ∧ ‖A.branchValue z-1‖ < 1/2 := by
    have ht := A.branchValue_analytic.continuousAt.tendsto
    rw [branchValue_zero] at ht
    simpa only [mem_ball,dist_eq_norm] using
      A.branchValue_analytic.eventually_analyticAt.and
        (ht.eventually (ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2)))
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [eventually_cobounded_le_norm ((B+1)/r),eventually_ne_cobounded 0]
    with t ht hn
  intro w hw
  apply hh
  rw [dist_zero_right,norm_div,div_lt_iff₀ (norm_pos_iff.mpr hn)]
  linarith [(div_le_iff₀ hr).mp ht]

theorem root_re_lower (hk : 1 < k) {u : ℂ} (hu : 0 ≤ u.re) (hn : u ≠ 0) :
    ‖u ^ (k:ℂ)⁻¹‖ * (1/2) ≤ (u ^ (k:ℂ)⁻¹).re := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have haa : |(Complex.log u * (k:ℂ)⁻¹).im| ≤ π/3 := by
    have ha := Complex.abs_arg_le_pi_div_two_iff.mpr hu
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,Complex.log_im,mul_zero,zero_add,abs_mul,abs_of_nonneg
        (by positivity : (0:ℝ) ≤ (k:ℝ)⁻¹),← div_eq_mul_inv,
      div_le_iff₀ (by positivity : (0:ℝ) < k)]
    nlinarith [Real.pi_pos]
  rw [Complex.cpow_def_of_ne_zero hn,Complex.norm_exp,Complex.exp_re,← Real.cos_pi_div_three]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) haa).trans
    (Real.cos_abs _).le

def outgoing (t w : ℂ) : ℂ := (1-w)^((k:ℂ)⁻¹) * A.branchValue (w/t)

theorem outgoing_positive (hk : 1 < k) :
    ∀ᶠ t in cobounded ℂ, ∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 1 → 0 < (A.outgoing t w).re := by
  filter_upwards [A.branchValue_uniform 1] with t ht
  intro w hw hn
  let u := (1-w)^((k:ℂ)⁻¹)
  have hu := root_re_lower hk (u:=1-w)
    (by rw [Complex.sub_re,Complex.one_re]; exact sub_nonneg.mpr (w.re_le_norm.trans hw))
    (sub_ne_zero.mpr hn.symm)
  have hn' : u ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (sub_ne_zero.mpr hn.symm))
  have he := mul_lt_mul_of_pos_left (ht w hw).2 (norm_pos_iff.mpr hn')
  rw [← norm_mul,mul_sub,mul_one] at he
  have hl := (neg_le_abs (u*A.branchValue (w/t) - u).re).trans
    (Complex.abs_re_le_norm _)
  rw [Complex.sub_re] at hl
  change 0 < (u*A.branchValue (w/t)).re
  change ‖u‖*(1/2) ≤ u.re at hu
  linarith

end HeunSpectralTrees.Operator
