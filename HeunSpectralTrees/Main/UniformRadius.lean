module

public import HeunSpectralTrees.Main.Exclusion
public import HeunSpectralTrees.Main.UniformBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exclusion of every smaller radius, uniformly in a bounded root family -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator
open Filter Bornology Geometry

variable {k : ℕ} {B : ℝ}

theorem uniform_radius (k : ℕ) (hB : 0 < B) :
    ∀ᶠ t in cobounded ℂ, ∀ A : Operator k, A.rootsBounded B →
      (∀ z, (A.Q k).rootMultiplicity z < k) →
      ∀ γ : ℝ → ℂ, IsShortestRay k (A.Q k) t γ → ∀ s, ‖t‖ ≤ ‖γ s‖ := by
  let R := outerThreshold k B
  let b := B+1
  let M := R+b+1+R
  let C := (M+B)^(k+1)
  have hR : 0 < R := by unfold R outerThreshold; positivity
  have hr : 0 ≤ R+b := by unfold b; positivity
  obtain ⟨L,_,h⟩ := uniform_branch k hB
  filter_upwards [h,eventually_ne_cobounded 0,eventually_cobounded_le_norm (R+1),
    eventually_cobounded_le_norm (M+121^k*|C|)] with t hu ht₀ ht hv
  intro A hb hm γ hγ
  have h₁ := A.inner_penalty_at (R:=R) (b:=b) (C:=C) hm hr
    (fun y hy => hb.no_root ((lt_add_one B).trans_le hy)) (fun _ hy => hb.eval_bound hy) hv
  have h₂ := A.circle_shortcut_at hm (A.shell_estimate_at (fun w hw =>
    ⟨(hu A hb w hw).1,(hu A hb w hw).2.1⟩) ht₀) ht₀
  exact A.turn_bound_of_ratio (R:=R) (fun _ hz => hb.ratio hB hz) hm hγ
    (A.ray_avoids_bounded_at hm h₁ h₂ ht γ hγ)

end HeunSpectralTrees.Operator
