module

public import HeunSpectralTrees.Geometry.Scaled
public import HeunSpectralTrees.Geometry.Meeting
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Contraction of two solutions with the same departure coefficient -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology ComplexConjugate

variable {k : ℕ} {Q : Polynomial ℂ} {t a : ℂ} {γ δ : ℝ → ℂ}

/-- After rescaling, the two k-th power equations give a scalar
differential equation for the difference of the trajectories. -/
theorem difference_equation {X Y V W D : ℂ}
    (he : X*V^k - Y*W^k = (X-Y)*D)
    (hn : X * velocitySlope k V W ≠ 0) :
    V-W = (X-Y) * ((D-W^k)/(X*velocitySlope k V W)) := by
  rw [← mul_div_assoc]
  apply (eq_div_iff hn).mpr
  have h : (V-W)*velocitySlope k V W = V^k - W^k := (Commute.all V W).mul_geom_sum₂ _
  rw [mul_left_comm, h]
  linear_combination he

theorem critical_slope (hk : 0 < k) (ha : a ≠ 0) :
    let b := a / (coneExponent k:ℂ)
    let C := a * velocitySlope k b b
    C ≠ 0 ∧ ((0-b^k)/C).re < 0 := by
  intro b C
  have hc := Complex.ofReal_ne_zero.mpr (coneExponent_pos k).ne'
  have hb : b ≠ 0 := div_ne_zero ha hc
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hC : C = a * ((k:ℂ)*b^(k-1)) := by unfold C; rw [velocitySlope_self]
  have hne : C ≠ 0 := hC.symm ▸ mul_ne_zero ha (mul_ne_zero hk' (pow_ne_zero _ hb))
  refine ⟨hne,?_⟩
  have he : (0-b^k)/C = ((-1 / (k * coneExponent k) : ℝ) : ℂ) := by
    rw [hC,zero_sub,← pow_sub_one_mul hk.ne' b]
    push_cast
    unfold b
    field_simp
  rw [he,Complex.ofReal_re]
  exact div_neg_of_neg_of_pos (by simp) (mul_pos (by positivity) (coneExponent_pos k))

theorem re_negative_contracts {f : ℝ → ℂ} {s : ℝ} (hs : 0 < s)
    {w U : ℂ} (hf : HasDerivAt f w s) (hu : U.re < 0) (he : w * (s:ℂ) = f s * U) :
    deriv (fun r => ‖f r‖ ^ 2) s ≤ 0 := by
  rw [hf.norm_sq.deriv,Complex.inner]
  apply mul_nonpos_of_nonneg_of_nonpos zero_le_two
  apply nonpos_of_mul_nonpos_right _ hs
  rw [← Complex.re_ofReal_mul,← mul_assoc,mul_comm (s:ℂ),he,mul_right_comm,Complex.mul_conj',
    ← Complex.ofReal_pow,Complex.re_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu.le

theorem contract_eq_near {f : ℝ → ℂ} (hc : Continuous f) (hf : f 0 = 0)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), DifferentiableAt ℝ f s ∧
      ∃ U : ℂ, U.re < 0 ∧ deriv f s * (s:ℂ) = f s * U) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), f s = 0 := by
  obtain ⟨ε,hε,hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have hanti : AntitoneOn (fun r => ‖f r‖ ^ 2) (Icc 0 ε) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.norm.pow 2).continuousOn
    · rw [interior_Icc]
      exact fun s hs => (hnear hs).1.hasDerivAt.norm_sq.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨hd,U,hu,he⟩ := hnear hs
      exact re_negative_contracts hs.1 hd.hasDerivAt hu he
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs
  have hle := hanti (left_mem_Icc.mpr hε.le) (Ioo_subset_Icc_self hs) hs.1.le
  simp only [hf,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hle
  exact norm_eq_zero.mp (by nlinarith)

end HeunSpectralTrees.Geometry
