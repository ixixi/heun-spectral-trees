module

public import HeunSpectralTrees.WidthClosure.SmallCircle
public import HeunSpectralTrees.WidthClosure.Control
public import HeunSpectralTrees.WidthClosure.Uniform
import Mathlib.Tactic.Linarith

/-! # Asymptotically real quotients at any sufficiently late fixed time -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Metric

variable {k : ℕ} {X : ℕ → Fin (k+1) → ℂ} {Y : Fin (k+1) → ℂ}
    {j : Fin (k+1)} {G : ℕ → ℝ → ℂ} {s : ℝ}

theorem late_ratio (hk : 2 ≤ k) (hX : ∀ n, X n ∈ normalizedTies k)
    (hY : Tendsto X atTop (𝓝 Y)) (hj : ∀ i, i ≠ j → Y i = 0) (hn : Y j ≠ 0)
    (hr : ∀ n, RayAt (X n,(0:ℂ)) (G n)) (hs : 0 < s)
    (hh : ∀ᶠ n in atTop, 1 < ‖G n s‖) :
    (∀ᶠ n in atTop, ‖departureRatio 0 (G n) s‖ ≤ 2) ∧
    Tendsto (fun n => (departureRatio 0 (G n) s).im) atTop (𝓝 0) := by
  have hu (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n in atTop, ‖departureRatio 0 (G n) s‖ ≤ 2 ∧
        |(departureRatio 0 (G n) s).im| < ε := by
    obtain ⟨δ,hδ,hel⟩ := bounded_perturbation hk s he
    obtain ⟨r,⟨hr₀,hr₁⟩,hu⟩ := start_circle hk hX hY hj hn hδ
    filter_upwards [hh,hu,residual_small hY hj hr₀ hδ] with n h₁ h₂ h₃
    have h₀ := (hr n).1 0 le_rfl
    obtain ⟨a,ha,hap,ha',hb⟩ := last_exit (hr n).2.1 h₀ hr₀ (le_refl 0)
      hs.le (by rw [h₀,norm_zero];exact hr₀.le) (hr₁.trans_lt h₁)
    exact hel a _ (fun u => residual (X n) (G n u)⁻¹) ha.1 ha.2.le
      (fun u h => perturbed_ode hk (hX n) (hr n) (hap.trans_le h.1))
      (fun u h => (h₃ _ (hb u h)).le) (h₂ _ (hr n) a hap ha')
  refine ⟨(hu _ one_pos).mono fun _ h => h.1,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [hu _ hε] with n h
  simpa [Real.dist_eq] using h.2

end HeunSpectralTrees.WidthClosure
