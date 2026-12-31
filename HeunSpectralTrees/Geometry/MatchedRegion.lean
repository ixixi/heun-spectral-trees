module

public import HeunSpectralTrees.Geometry.MatchedDefect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One pair of analytic coefficients valid for every later inner exit -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {H : ℂ → ℂ} {V R : AnnularPair → ℂ} {ρ r K : ℝ}

def AnnularDomain (k m : ℕ) (H : ℂ → ℂ) (V R : AnnularPair → ℂ) (ρ r : ℝ) : Prop :=
  ∀ z u : ℂ, ‖z‖ < ρ → ‖u‖ < r⁻¹ →
    AnalyticAt ℂ V (z,u) ∧ AnalyticAt ℂ R (z,u) ∧
      SolvesDilation (collisionExponent k m) (annularForm k H) V R (z,u)

theorem NormalizedAnnulus.domain (hn : NormalizedAnnulus k m H V R) :
    ∃ ρ > (0:ℝ), ∃ r > (1:ℝ), AnnularDomain k m H V R ρ r := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff_ball.mp
    (hn.regular.eventually_analyticAt.and (hn.residue.eventually_analyticAt.and hn.solves))
  let r := max 2 ε⁻¹
  have hr : 1 < r := (show (1:ℝ) < 2 by norm_num).trans_le (le_max_left _ _)
  refine ⟨ε,hε,r,hr,?_⟩
  intro z u hz hu
  apply h
  rw [mem_ball,dist_zero_right,Prod.norm_def]
  exact max_lt hz (hu.trans_le ((inv_le_comm₀ (zero_lt_one.trans hr) hε).mpr (le_max_right _ _)))

def MatchesInterior (k m : ℕ) (H : ℂ → ℂ) (V R : AnnularPair → ℂ) (D A : ℂ → ℂ)
    (r K : ℝ) (b : ℂ) : Prop :=
  ∃ F : ℂ → ℂ, (∀ z ∈ innerPatch K, HasDerivAt F (perturbedForm k m H b z) z) ∧
    Tendsto F (𝓝[innerSlit] 1) (𝓝 0) ∧
    ∀ L : ℂ, Complex.exp L = b → ∀ w ∈ exteriorSlit r ∩ ball (0:ℂ) K,
      Complex.exp ((collisionExponent k m:ℂ)*L) * F w =
        annularValue (collisionExponent k m) V R b (L+Complex.log w) +
          Complex.exp ((collisionExponent k m:ℂ)*L) * (D b - L*A b)

theorem NormalizedAnnulus.match_interior (hn : NormalizedAnnulus k m H V R)
    (hk : 0 < k) (hH : AnalyticAt ℂ H 0)
    (hρ : 0 < ρ) (hr : 1 < r) (hd : AnnularDomain k m H V R ρ r) :
    ∃ D A, MatchedDefect k m H D A ∧
      ∀ᶠ K : ℝ in atTop, ∀ᶠ b in 𝓝 (0:ℂ), MatchesInterior k m H V R D A r K b := by
  obtain ⟨M,hM,hD⟩ := ((eventually_gt_atTop r).and (hn.matched hH)).exists
  refine ⟨_,_,hD,?_⟩
  filter_upwards [eventually_gt_atTop M] with K hK
  have hK' := (hr.trans hM).trans hK
  have hK'' := zero_lt_one.trans hK'
  filter_upwards [small_dilation_analytic hH hK'',ball_mem_nhds (0:ℂ) (div_pos hρ hK'')]
    with b hb hb'
  obtain ⟨F,hF,h₀⟩ := perturbed_primitive hk m hK' hb
  refine ⟨F,hF,h₀,fun L hL w hw => annular_join hL hr hM hK hb hF h₀ ?_ hw⟩
  intro z hz
  have hu : ‖z⁻¹‖ < r⁻¹ := by
    rw [norm_inv]
    exact (inv_lt_inv₀ ((zero_lt_one.trans hr).trans hz.1.1) (zero_lt_one.trans hr)).mpr hz.1.1
  have hv : ‖b*z‖ < ρ := by
    rw [mem_ball,dist_zero_right] at hb'
    have hh := hz.2
    rw [mem_ball,dist_zero_right] at hh
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hh.le (norm_nonneg _)).trans_lt ((lt_div_iff₀ hK'').mp hb')
  exact (hd _ _ hv hu).2.2

end HeunSpectralTrees.Geometry
