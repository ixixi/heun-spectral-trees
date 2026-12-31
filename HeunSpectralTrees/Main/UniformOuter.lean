module

public import HeunSpectralTrees.Main.UniformRadius
public import HeunSpectralTrees.Main.UniformNormalization
import Mathlib.Tactic.Linarith

/-! # Exterior uniqueness and height with constants independent of the root configuration -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator
open Filter Bornology Geometry

variable {k : ℕ} {B : ℝ}

theorem uniform_outer (hk : 1 < k) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in cobounded ℂ, ∀ A : Operator k, A.rootsBounded B →
      (∀ z, (A.Q k).rootMultiplicity z < k) →
      (A.Q k).eval t ≠ 0 ∧ ¬ IsTie k (A.Q k) t ∧
      |metricHeight k (A.Q k) t - Real.log ‖t‖ - heightConstant k| ≤ C/‖t‖ := by
  obtain ⟨C,hC,h⟩ := uniform_branch k hB
  refine ⟨C,hC,?_⟩
  filter_upwards [h,uniform_radius k hB,eventually_ne_cobounded 0,
    eventually_cobounded_le_norm (B+1)] with t hu hv ht hq
  intro A hb hm
  have hh := hu A hb
  have hr := hv A hb hm
  have h₁ (w : ℂ) (hw : ‖w‖ ≤ 1) :
      AnalyticAt ℂ A.branchValue (w/t) ∧ ‖A.branchValue (w/t)-1‖ < 1/2 := by
    obtain ⟨ha,hl,_⟩ := hh w (by linarith)
    exact ⟨ha,hl⟩
  have ha := A.outgoing_analytic_at (t:=t) (fun w hw => by
    obtain ⟨ha,hl,_⟩ := hh w (by linarith)
    exact ⟨ha,hl⟩)
  have hc := A.outgoing_slope_continuous_at ha h₁
  have he := A.phase_one_at hm hr ha ht
  have hn := hb.no_root ((lt_add_one B).trans_le hq)
  refine ⟨hn,(A.no_outer_tie_at hk hm hr he ht h₁ hn).2,?_⟩
  rw [A.radial_height_eq_at hm hr he (A.outgoing_primitive_at ha) ha hc ht]
  exact A.radial_normalization hc (fun w hw => (hh w (by linarith)).2.2)

end HeunSpectralTrees.Operator
