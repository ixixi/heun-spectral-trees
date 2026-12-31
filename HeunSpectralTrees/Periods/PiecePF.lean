module

public import HeunSpectralTrees.Periods.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Boundary values for the fixed-projection Picard–Fuchs operator -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t s : ℂ} {z y : ℝ → ℂ} {R : ℝ}

theorem piece_pf_center (hk : 2 ≤ k) (hQ : Q.natDegree ≤ k + 1)
    (hz : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ z x)
    (hy : ContinuousOn y (Ioo 0 1))
    (hn : ∀ x ∈ Ioo (0 : ℝ) 1, z x - t ≠ 0)
    (hc : ∀ x ∈ Ioo (0 : ℝ) 1, Q.eval (z x) * y x ^ k = z x - t)
    (hR : 0 < R) (hr : ∀ x ∈ Ioo (0:ℝ) 1, ‖invGap t z x‖ ≤ R)
    (hi : Integrable (pathDensity t z y) pathMeasure) {p q : ℂ}
    (h₀ : Tendsto (pathBracket k Q t z y) (𝓝[>] 0) (𝓝 p))
    (h₁ : Tendsto (pathBracket k Q t z y) (𝓝[<] 1) (𝓝 q)) :
    -alpha k * pfOperator k Q (etaGerm k t z y) t = q-p := by
  have hU : ContinuousOn (invGap t z) (Ioo 0 1) := fun x hx =>
    (((hz x hx).continuousAt.sub continuousAt_const).inv₀ (hn x hx)).continuousWithinAt
  obtain ⟨hint,hi'⟩ := pathOperator_integral hk hQ hR hn hU hr hi
  rw [etaGerm,hi']
  let G := fun x => -alpha k * pathOperator k Q t (z x) (pathDensity t z y x)
  have hg : Integrable G pathMeasure := hint.const_mul _
  have hiG : IntervalIntegrable G volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]
    exact hg
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (pathBracket k Q t z y) (G x) x :=
    bracket_derivative hk hQ (hz x hx) (hy.continuousAt (isOpen_Ioo.mem_nhds hx))
      (hn x hx) ((show ∀ᶠ a : ℝ in 𝓝 x, a ∈ Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds hx).mono hc)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd hiG h₀ h₁
  rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc] at hh
  rw [← integral_const_mul]
  exact hh

theorem shift_bound (hR : 0 < R) (hs : s ∈ ball t (1/(2*R))) {x : ℝ}
    (hr : ‖invGap t z x‖ ≤ R) (hn : z x-t ≠ 0) : ‖invGap s z x‖ ≤ 2*R := by
  have hu : 1/2 ≤ ‖shiftFactor t s z x‖ := by
    have h := norm_sub_norm_le (1:ℂ) ((s-t)*invGap t z x)
    rw [norm_one,norm_mul] at h
    rw [mem_ball,dist_eq_norm,lt_div_iff₀ (by positivity : 0 < 2*R)] at hs
    unfold shiftFactor
    linarith [mul_le_mul_of_nonneg_left hr (norm_nonneg (s-t))]
  rw [invGap,shift_gap s hn,mul_inv,norm_mul,← invGap,norm_inv]
  apply (mul_le_mul hr (inv_anti₀ (by norm_num : 0 < (1:ℝ)/2) hu)
    (by positivity) hR.le).trans
  rw [one_div,inv_inv,mul_comm]

theorem piece_pf (hk : 2 ≤ k) (hQ : Q.natDegree ≤ k + 1)
    (hz : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ z x)
    (hy : ContinuousOn y (Ioo 0 1))
    (hn : ∀ x ∈ Ioo (0 : ℝ) 1, z x - t ≠ 0)
    (hc : ∀ x ∈ Ioo (0 : ℝ) 1, Q.eval (z x) * y x ^ k = z x - t)
    (hR : 0 < R) (hr : ∀ x ∈ Ioo (0:ℝ) 1, ‖invGap t z x‖ ≤ R)
    (hi : Integrable (pathDensity t z y) pathMeasure)
    (hs : s ∈ ball t (1/(2*R))) {p q : ℂ}
    (h₀ : Tendsto (pathBracket k Q s z (shiftedLift k t s z y)) (𝓝[>] 0) (𝓝 p))
    (h₁ : Tendsto (pathBracket k Q s z (shiftedLift k t s z y)) (𝓝[<] 1) (𝓝 q)) :
    -alpha k * pfOperator k Q (etaGerm k t z y) s = q-p := by
  have hU : ContinuousOn (invGap t z) (Ioo 0 1) := fun x hx =>
    (((hz x hx).continuousAt.sub continuousAt_const).inv₀ (hn x hx)).continuousWithinAt
  have hshift (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : shiftFactor t s z x ∈ Complex.slitPlane :=
    transport_slit hR (ball_subset_closedBall hs) (hr x hx)
  have hn' (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : z x - s ≠ 0 := by
    rw [shift_gap s (hn x hx)]
    exact mul_ne_zero (hn x hx) (Complex.slitPlane_ne_zero (hshift x hx))
  have hU' : ContinuousOn (invGap s z) (Ioo 0 1) := fun x hx =>
    (((hz x hx).continuousAt.sub continuousAt_const).inv₀ (hn' x hx)).continuousWithinAt
  have hS : 0 < 2*R := by positivity
  have hs' := fun x hx => shift_bound hR hs (hr x hx) (hn x hx)
  let Y := shiftedLift k t s z y
  have hy' : ContinuousOn Y (Ioo 0 1) := hy.mul
    ((continuousOn_const.sub (continuousOn_const.mul hU)).cpow continuousOn_const hshift)
  have hi' : Integrable (pathDensity s z Y) pathMeasure := shifted_integrable k hR hU hr hn hi hs
  refine Eq.trans ?_ (piece_pf_center hk hQ hz hy' hn'
    (fun x hx => shifted_cover s hk (hn x hx) (hc x hx)) hS hs' hi' h₀ h₁)
  unfold etaGerm
  rw [pfOperator,pfOperator]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [transport_jet _ _ hR hU hr hi hs,
    transport_derivative_at_center _ _ _ hS hU' hs' hi']
  congr 1
  apply integral_congr_ae
  filter_upwards [show Ioo (0 : ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo]
    with x hx
  exact shifted_term k (k-j) y (hn x hx) (Complex.slitPlane_ne_zero (hshift x hx))

end HeunSpectralTrees.Periods
