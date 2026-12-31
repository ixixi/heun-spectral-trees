module

public import HeunSpectralTrees.Geometry.RootRepresentation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Differentiating the list of signed action branches -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {θ ρ r s B a : ℝ} {V R : AnnularPair → ℂ} {A D C : ℂ → ℂ}
    {b L v : ℂ}


def branchRate (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ) (θ : ℝ)
    (A D C : ℂ → ℂ) (b L : ℂ) :=
  deriv A b - branchScale k m P ξ θ * Complex.exp ((collisionExponent k m:ℂ)*L) *
    ((collisionExponent k m:ℂ) * b⁻¹ * (D b - L*C b) +
      deriv D b - b⁻¹ * C b - L * deriv C b)

theorem rootBranch_an (hA : AnalyticAt ℂ A b) (hD : AnalyticAt ℂ D b)
    (hC : AnalyticAt ℂ C b) (hb : b / phase (θ-a) ∈ Complex.slitPlane) :
    AnalyticAt ℂ (rootBranch k m P ξ θ a A D C) b ∧
    deriv (rootBranch k m P ξ θ a A D C) b =
      branchRate k m P ξ θ A D C b (rayLog (θ-a) b) := by
  obtain ⟨hl,hl'⟩ := rayLog_regular hb
  constructor
  · exact hA.sub (analyticAt_const.mul ((analyticAt_const.mul hl).cexp'.mul
      (hD.sub (hl.mul hC))))
  have hv := ((hl'.const_mul (collisionExponent k m:ℂ)).cexp.mul
    (hD.differentiableAt.hasDerivAt.sub (hl'.mul hC.differentiableAt.hasDerivAt))).const_mul
      (branchScale k m P ξ θ)
  have hh := (hA.differentiableAt.hasDerivAt.sub hv).deriv
  change deriv (rootBranch k m P ξ θ a A D C) b = _ at hh
  rw [hh,branchRate,Pi.sub_apply,Pi.mul_apply]
  ring

theorem RootExpansion.branch_analytic
    (hx : RootExpansion k m P ξ V R ρ r D C) (hA : AnalyticAt ℂ A 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase (θ-a)))) :
    ∀ᶠ i in l, AnalyticAt ℂ (rootBranch k m P ξ θ a A D C) (u i) ∧
      deriv (rootBranch k m P ξ θ a A D C) (u i) =
        branchRate k m P ξ θ A D C (u i) (rayLog (θ-a) (u i)) := by
  have h := tendsto_nhds_of_tendsto_nhdsWithin hb
  filter_upwards [rayLog_limit (hb.eventually self_mem_nhdsWithin) hv,
    h.eventually hA.eventually_analyticAt,h.eventually hx.defect.analytic.eventually_analyticAt,
    h.eventually hx.defect.analyticResidual.eventually_analyticAt] with i hi h₁ h₂ h₃
  exact rootBranch_an h₁ h₂ h₃ hi.2

theorem branchScale_polar (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ)
    {φ : ℝ} (hb : b ≠ 0) (hL : L = (Real.log ‖b‖:ℂ) + (φ:ℂ)*Complex.I) :
    branchScale k m P ξ θ * Complex.exp ((collisionExponent k m:ℂ)*L) =
      (collisionScale k m P ξ b:ℂ) * phase (collisionExponent k m * (φ-θ)) := by
  rw [hL,polar_exponential (norm_pos_iff.mpr hb),branchScale,collisionScale,
    Complex.ofReal_div,mul_sub,phase_sub]
  ring

theorem branchScale_one (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ)
    (hα : collisionExponent k m = 1) :
    branchScale k m P ξ θ =
      (↑(‖P.eval ξ‖ ^ (1/(k:ℝ))):ℂ)⁻¹ / phase θ := by
  rw [branchScale,hα,one_mul]

theorem complex_dslope {g : ℂ → ℂ} (hb : b ≠ 0) :
    b*dslope g 0 b = g b-g 0 := by
  rw [dslope_of_ne _ hb,slope_def_field,sub_zero,mul_div_cancel₀ _ hb]

theorem analytic_dslope_limit (hA : AnalyticAt ℂ A 0) (hb : Tendsto u l (𝓝[≠] 0)) :
    Tendsto (fun i => dslope A 0 (u i)) l (𝓝 (deriv A 0)) := by
  simpa only [dslope_same] using! (continuousAt_dslope_same.mpr hA.differentiableAt).tendsto.comp
    (tendsto_nhds_of_tendsto_nhdsWithin hb)

end HeunSpectralTrees.Geometry
