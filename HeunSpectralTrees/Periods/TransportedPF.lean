module

public import HeunSpectralTrees.Periods.Shift

/-!
# The two-ended equation on a neighborhood, not just at its center
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t s b : ℂ} {z y : ℝ → ℂ}

theorem pf_transported (hk : 2 ≤ k) (hQ : Q.natDegree ≤ k + 1)
    (hb : b^k = 1) (hb' : b ≠ 1)
    (hz : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ z x)
    (hy : ContinuousOn y (Ioo 0 1))
    (hn : ∀ x ∈ Ioo (0 : ℝ) 1, z x - t ≠ 0)
    (hc : ∀ x ∈ Ioo (0 : ℝ) 1, Q.eval (z x) * y x ^ k = z x - t)
    (h₀ : Tendsto z (𝓝[>] 0) (cobounded ℂ))
    (h₁ : Tendsto z (𝓝[<] 1) (cobounded ℂ))
    (hb₀ : Tendsto (fun x => z x * y x) (𝓝[>] 0) (𝓝 b))
    (hb₁ : Tendsto (fun x => z x * y x) (𝓝[<] 1) (𝓝 1))
    (hi : Integrable (pathDensity t z y) pathMeasure) :
    AnalyticAt ℂ (transportedPeriod k b t z y) t ∧
    ∀ᶠ s in 𝓝 t, pfOperator k Q (transportedPeriod k b t z y) s = -1 / ((k : ℂ)-1) := by
  have hU : ContinuousOn (invGap t z) (Ioo 0 1) := fun x hx =>
    (((hz x hx).continuousAt.sub continuousAt_const).inv₀ (hn x hx)).continuousWithinAt
  obtain ⟨R,hR,hr⟩ := gap_bound hU h₀ h₁
  refine ⟨analyticAt_const.mul (transport_analytic (alpha k) t hR hU hr hi), ?_⟩
  filter_upwards [ball_mem_nhds t (by positivity : 0 < 1/(2*R))] with s hs
  have hshift (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : shiftFactor t s z x ∈ Complex.slitPlane :=
    transport_slit hR (ball_subset_closedBall hs) (hr x hx)
  have hn' (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : z x - s ≠ 0 := by
    rw [shift_gap s (hn x hx)]
    exact mul_ne_zero (hn x hx) (Complex.slitPlane_ne_zero (hshift x hx))
  have hU' : ContinuousOn (invGap s z) (Ioo 0 1) := fun x hx =>
    (((hz x hx).continuousAt.sub continuousAt_const).inv₀ (hn' x hx)).continuousWithinAt
  obtain ⟨S,hS,hs'⟩ := gap_bound hU' h₀ h₁
  let Y := shiftedLift k t s z y
  have hy' : ContinuousOn Y (Ioo 0 1) := hy.mul
    ((continuousOn_const.sub (continuousOn_const.mul hU)).cpow continuousOn_const hshift)
  have hi' : Integrable (pathDensity s z Y) pathMeasure := shifted_integrable k hR hU hr hn hi hs
  have he := (pf_two_ended hk hQ hb hb' hz hy' hn'
    (fun x hx => shifted_cover s hk (hn x hx) (hc x hx)) h₀ h₁
    (shifted_end k t s h₀ hb₀) (shifted_end k t s h₁ hb₁) hi').2
  refine Eq.trans ?_ he
  unfold transportedPeriod
  rw [pf_const_mul, pf_const_mul, pfOperator, pfOperator]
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
