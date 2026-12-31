module

public import HeunSpectralTrees.Main.Outgoing
public import HeunSpectralTrees.Geometry.Primitive
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single chart up to the outgoing tip -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology Metric Bornology Set
variable {k : ℕ} (A : Operator k)

theorem in_outer_ball {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1) : w ∈ ball (-1:ℂ) 2 := by
  have h := parallelogram_law_with_norm ℝ w (1:ℂ)
  rw [norm_one] at h
  rw [mem_ball,dist_eq_norm,sub_neg_eq_add]
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), norm_nonneg w]

theorem outgoing_zero (t : ℂ) : A.outgoing t 0 = 1 := by
  simp only [outgoing,sub_zero,Complex.one_cpow,zero_div,branchValue_zero,mul_one]

theorem outgoing_analytic_at
    {t : ℂ} (ht : ∀ w : ℂ, ‖w‖ ≤ 3 →
      AnalyticAt ℂ A.branchValue (w/t) ∧ ‖A.branchValue (w/t) - 1‖ < 1/2) :
    ∀ w ∈ ball (-1:ℂ) 2, AnalyticAt ℂ (A.outgoing t) w := by
  intro w hw
  rw [mem_ball,dist_eq_norm,sub_neg_eq_add] at hw
  have hw' : ‖w‖ ≤ 3 := by
    have h := norm_sub_le (w+1) 1
    rw [add_sub_cancel_right,norm_one] at h
    linarith
  have hs : 1-w ∈ Complex.slitPlane := Or.inl (by
    have h := (w+1).re_le_norm.trans_lt hw
    rw [Complex.add_re,Complex.one_re] at h
    rw [Complex.sub_re,Complex.one_re]
    linarith)
  have h₁ : AnalyticAt ℂ (fun u : ℂ => (1-u)^((k:ℂ)⁻¹)) w :=
    (analyticAt_const.sub analyticAt_id).cpow analyticAt_const hs
  have h₂ : AnalyticAt ℂ (fun u : ℂ => u / t) w := by
    simp only [div_eq_mul_inv]
    exact analyticAt_id.mul analyticAt_const
  exact h₁.mul ((ht w hw').1.comp (f:=fun u : ℂ => u / t) (x:=w) h₂)

theorem outgoing_analytic :
    ∀ᶠ t in cobounded ℂ, ∀ w ∈ ball (-1:ℂ) 2, AnalyticAt ℂ (A.outgoing t) w := by
  filter_upwards [A.branchValue_uniform 3] with t ht
  exact A.outgoing_analytic_at ht

def IsOutgoingPrimitive (t : ℂ) (P : ℂ → ℂ) : Prop :=
  P 0 = 0 ∧ ∀ w ∈ ball (-1:ℂ) 2, HasDerivAt P (dslope (A.outgoing t) 0 w) w

theorem outgoing_primitive_at
    {t : ℂ} (ht : ∀ w ∈ Metric.ball (-1:ℂ) 2, AnalyticAt ℂ (A.outgoing t) w) :
    ∃ P : ℂ → ℂ, A.IsOutgoingPrimitive t P := by
  have h0 : ball (-1:ℂ) 2 ∈ 𝓝 0 := isOpen_ball.mem_nhds
    (in_outer_ball (by norm_num) zero_ne_one)
  have hd : DifferentiableOn ℂ (dslope (A.outgoing t) 0) (ball (-1:ℂ) 2) :=
    (Complex.differentiableOn_dslope h0).mpr
      fun w hw => (ht w hw).differentiableAt.differentiableWithinAt
  exact hd.isExactOn_ball.with_val_at 0 0

theorem outgoing_primitive :
    ∀ᶠ t in cobounded ℂ, ∃ P : ℂ → ℂ, A.IsOutgoingPrimitive t P := by
  filter_upwards [A.outgoing_analytic] with t ht
  exact A.outgoing_primitive_at ht

theorem outgoing_pow (t w : ℂ) :
    A.outgoing t w ^ k = (1-w) / (A.Q k).reverse.eval (w/t) := by
  rw [outgoing, mul_pow, Complex.cpow_nat_inv_pow _ A.pos.ne',
    branchValue_pow,div_eq_mul_inv (1-w)]

theorem outgoing_at_inv {t z : ℂ} (ht : t ≠ 0) (hz : z ≠ 0) :
    A.outgoing t (t/z) ^ k = z^k * (z-t) / (A.Q k).eval z := by
  rw [outgoing_pow, show t/z/t = z⁻¹ by field_simp]
  let _ : Invertible z := invertibleOfNonzero hz
  have h := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) z (A.Q k)
  rw [Polynomial.eval₂_id, Polynomial.eval₂_id, invOf_eq_inv, A.degree_top] at h
  rw [← h, mul_comm ((A.Q k).reverse.eval _), ← div_div, pow_succ,
    mul_div_mul_left _ _ (pow_ne_zero _ hz), sub_div z t z, div_self hz]

end HeunSpectralTrees.Operator
