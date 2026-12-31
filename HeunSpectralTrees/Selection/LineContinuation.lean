module

public import HeunSpectralTrees.Selection.Parameters
public import HeunSpectralTrees.Selection.Continuation
public import HeunSpectralTrees.Selection.DetBounds

/-!
# Continuation for the characteristic polynomial on affine lines
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Metric

namespace HeunSpectralTrees.Selection

variable {k : ℕ} (A : Operator k) (n : ℕ) (x y : JointPoint k)

def jointDet : ℂ := ((withLeading x.1 A).matrix n).charpoly.eval x.2

def normalizedDet : ℝ := Real.log ‖jointDet A n x‖ / ((n:ℝ)+1)

theorem line_polynomial :
    ∃ p : ℂ[X], p.natDegree ≤ n+1 ∧ ∀ s : ℂ, jointDet A n (x + s • y) = p.eval s := by
  exact (leading_line A x y).charpoly_eval x.2 y.2 n

theorem line_estimate {r : ℝ} {z : ℂ} (hr : 0 < r)
    (hne : ∀ w : ℂ, ‖w‖ < r → jointDet A n (x + w • y) ≠ 0) (hz : ‖z‖ ≤ r/2) :
    |normalizedDet A n (x + z • y) - normalizedDet A n x| ≤ ‖z‖/(r/2) := by
  obtain ⟨p,hp,he⟩ := line_polynomial A n x y
  have hn (w : ℂ) (hw : ‖w‖ < r) : p.eval w ≠ 0 := by rw [← he]; exact hne _ hw
  have h := normalized_log_eval_bound (Nat.succ_pos n) hp hr hn hz
  simpa only [normalizedDet, ← he, zero_smul, add_zero, Nat.cast_succ] using! h

theorem continue_normalizedDet {r : ℝ} {U : JointPoint k → ℝ} (hr : 0 < r)
    (hne : ∀ᶠ i in atTop, ∀ s : ℂ, ‖s‖ < r → jointDet A i (x + s • y) ≠ 0)
    (hU : AnalyticOnNhd ℝ (fun s : ℂ ↦ U (x + s • y)) (ball 0 r))
    (hlim : ∀ᶠ w in 𝓝 x, Tendsto (fun i ↦ normalizedDet A i w) atTop (𝓝 (U w))) :
    ∀ s : ℂ, ‖s‖ < r → Tendsto
      (fun i ↦ normalizedDet A i (x + s • y)) atTop (𝓝 (U (x + s • y))) := by
  choose p hp he using fun i ↦ line_polynomial A i x y
  have he' (i : ℕ) (s : ℂ) : normalizedDet A i (x + s • y) =
      Real.log ‖(p i).eval s‖ / ((i+1 : ℕ) : ℝ) := by rw [normalizedDet, he i, Nat.cast_succ]
  have hn : ∀ᶠ i in atTop, ∀ s : ℂ, ‖s‖ < r → (p i).eval s ≠ 0 := by
    filter_upwards [hne] with i hi
    intro s hs
    rw [← he i]
    exact hi _ hs
  simp only [he']
  refine continue_log_polynomials hr Nat.succ_pos hp hn hU ?_
  have ht : Tendsto (fun s : ℂ ↦ x + s • y) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun s : ℂ ↦ x + s • y) := by fun_prop
    simpa only [zero_smul, add_zero] using hc.tendsto 0
  simpa only [he'] using ht.eventually hlim

end HeunSpectralTrees.Selection
