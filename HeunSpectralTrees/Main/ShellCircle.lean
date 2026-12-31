module

public import HeunSpectralTrees.Main.Shell
import Mathlib.Tactic.Linarith

/-! # Two chords suffice to return to the same circle -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator
open Filter Bornology Geometry
variable {k : ℕ} (A : Operator k) {t w : ℂ}

theorem two_chords (hw : ‖w‖ = ‖t‖) :
    ∃ y : ℂ, ‖y‖ = ‖t‖ ∧ ‖y-t‖ ≤ 3*‖t‖/2 ∧ ‖w-y‖ ≤ 3*‖t‖/2 := by
  let u := t * Complex.I
  have hu : ‖u‖ = ‖t‖ := by rw [show u = t*Complex.I from rfl,norm_mul,Complex.norm_I,mul_one]
  have hl (x : ℂ) (hx : ‖x‖^2 ≤ 2*‖t‖^2) : ‖x‖ ≤ 3*‖t‖/2 := by
    nlinarith [norm_nonneg t]
  have he : ‖u-t‖ = ‖u+t‖ := by
    rw [show u-t = (u+t)*Complex.I by
      unfold u
      rw [add_mul,mul_assoc,Complex.I_mul_I]
      ring, norm_mul,Complex.norm_I,mul_one]
  have ht : ‖u-t‖ ≤ 3*‖t‖/2 := by
    have h := parallelogram_law_with_norm ℝ u t
    rw [hu,he] at h
    exact hl _ (by rw [he]; linarith)
  have h := parallelogram_law_with_norm ℝ w u
  rw [hu,hw] at h
  by_cases h' : ‖w-u‖^2 ≤ 2*‖t‖^2
  · exact ⟨u,hu,ht,hl _ h'⟩
  refine ⟨-u,by rw [norm_neg,hu],?_,?_⟩
  · rwa [show -u-t = -(u+t) by ring,norm_neg,← he]
  · rw [sub_neg_eq_add]
    exact hl _ (by linarith)

theorem circle_shortcut_at (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (hu : ∀ z : ℂ, ‖t‖/4 ≤ ‖z‖ → density k (A.Q k) t z ≤ 40/‖t‖) (ht : t ≠ 0) :
    ∀ w : ℂ, ‖w‖ = ‖t‖ →
      distanceTo k (A.Q k) t t {w} ≤ 120 := by
  intro w hw
  obtain ⟨y,hy,hl,hr⟩ := two_chords hw
  refine (distanceTo_triangle A.pos A.degree_top hm t t y w).trans ?_
  exact (add_le_add (A.shell_chord hm ht hu rfl hy hl)
    (A.shell_chord hm ht hu hy hw hr)).trans (by norm_num)

theorem circle_shortcut (hm : ∀ z, (A.Q k).rootMultiplicity z < k) :
    ∀ᶠ t in cobounded ℂ, ∀ w : ℂ, ‖w‖ = ‖t‖ →
      distanceTo k (A.Q k) t t {w} ≤ 120 := by
  filter_upwards [A.shell_estimate,eventually_ne_cobounded 0] with t hu ht
  exact A.circle_shortcut_at hm hu ht

end HeunSpectralTrees.Operator
