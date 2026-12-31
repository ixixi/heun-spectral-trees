module

public import HeunSpectralTrees.Periods.AlongPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# The Picard–Fuchs equation on a transported two-ended path

The orientation is from the end over b to the end over 1. The inverse-gap
bound follows from escape to infinity on both tails. The normalization
is the factor obtained by subtracting the deck translate of a relative path.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t b : ℂ} {z y : ℝ → ℂ}

theorem gap_bound (hc : ContinuousOn (invGap t z) (Ioo 0 1))
    (h₀ : Tendsto z (𝓝[>] 0) (cobounded ℂ))
    (h₁ : Tendsto z (𝓝[<] 1) (cobounded ℂ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ Ioo (0 : ℝ) 1, ‖invGap t z x‖ ≤ R := by
  have hb (l : Filter ℝ) (h : Tendsto z l (cobounded ℂ)) :
      {x : ℝ | ‖invGap t z x‖ ≤ 1} ∈ l := by
    filter_upwards [((Metric.tendsto_dist_right_cobounded_atTop t).comp h).eventually
      (eventually_ge_atTop 1)] with x hx
    change 1 ≤ dist (z x) t at hx
    rw [dist_eq_norm] at hx
    exact show ‖invGap t z x‖ ≤ 1 by rw [invGap, norm_inv]; exact inv_le_one_of_one_le₀ hx
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hb _ h₀)
  obtain ⟨b,hb,hb'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hb _ h₁)
  have hs : Icc a b ⊆ Ioo (0 : ℝ) 1 :=
    fun x hx => ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
  obtain ⟨R,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.mono hs)
  refine ⟨max 1 R, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx
  rcases lt_or_ge x a with ha₁|ha₁
  · exact le_trans (ha' ⟨hx.1,ha₁⟩) (le_max_left _ _)
  rcases lt_or_ge b x with hb₁|hb₁
  · exact le_trans (hb' ⟨hb₁,hx.2⟩) (le_max_left _ _)
  exact le_trans (hr x ⟨ha₁,hb₁⟩) (le_max_right _ _)

def transportedPeriod (k : ℕ) (b t : ℂ) (z y : ℝ → ℂ) (s : ℂ) :=
  (k : ℂ)⁻¹ / (1-b) * transportIntegral (alpha k) t (invGap t z) (pathDensity t z y) s

theorem pf_two_ended (hk : 2 ≤ k) (hQ : Q.natDegree ≤ k + 1)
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
    pfOperator k Q (transportedPeriod k b t z y) t = -1 / ((k : ℂ)-1) := by
  have hU : ContinuousOn (invGap t z) (Ioo 0 1) := fun x hx =>
    (((hz x hx).continuousAt.sub continuousAt_const).inv₀ (hn x hx)).continuousWithinAt
  obtain ⟨R,hR,hr⟩ := gap_bound hU h₀ h₁
  have hA := transport_analytic (alpha k) t hR hU hr hi
  refine ⟨analyticAt_const.mul hA, ?_⟩
  obtain ⟨hint,hi'⟩ := pathOperator_integral hk hQ hR hn hU hr hi
  unfold transportedPeriod
  rw [pf_const_mul, hi']
  apply normalized_end_difference hk hb'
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
  have hs₀ : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hs₁ : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd hiG
    (bracket_end hb h₀ hb₀ (hs₀.mono hc))
    (bracket_end (one_pow k) h₁ hb₁ (hs₁.mono hc))
  rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc] at hh
  rw [← integral_const_mul]
  exact hh

end HeunSpectralTrees.Periods
