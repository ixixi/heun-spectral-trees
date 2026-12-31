module

public import HeunSpectralTrees.Main.RayConvolution
public import HeunSpectralTrees.Main.RayEquation
public import HeunSpectralTrees.Selection.RankFubini
import Mathlib.Tactic.Linarith

/-! # Fubini for a Cauchy integral over an entire ray -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Selection Geometry Set Filter Topology
variable {φ : ℂ → ℂ} {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ : ℝ → ℂ} {ξ : Fin (k+1) → ℂ}

theorem field_fubini (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hc : HasCompactSupport φ) (hp : Continuous φ) :
    Integrable (fun z => rayField γ z * φ z) volume ∧
    IntegrableOn (fun s => poleMoment φ (γ s)) (Ioi 0) ∧
    (∫ z, rayField γ z * φ z) = ∫ s in Ioi (0:ℝ), poleMoment φ (γ s) := by
  obtain ⟨ξ,hξ⟩ := exists_root_labels hd
  have hw : ξ 0 ∉ range γ := by
    rintro ⟨s,hs⟩
    have h : Q.eval (γ s) ≠ 0 := by
      rcases le_or_gt s 0 with h|h
      · rwa [hγ.1 s h]
      exact (hγ.regular hk hd hm h).2
    exact labelled_ne hξ h 0 hs
  have hi := ray_test_integrable hγ hk hd hQ hm hw hp hc
  have hl := hi.integral_prod_left
  have he := integral_integral_swap (f := fun z s => 1/(z-γ s)*φ z) hi
  simp only [integral_mul_const (μ := volume.restrict (Ioi (0:ℝ)))] at hl he
  exact ⟨hl,hi.integral_prod_right,he⟩

theorem poleMoment_decay (hc : HasCompactSupport φ) (hp : Continuous φ)
    (he : Tendsto (fun s => ‖γ s‖) atTop atTop) :
    Tendsto (fun s => poleMoment φ (γ s)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hc.isCompact.exists_bound_of_continuousOn
      (continuousOn_id' (s := tsupport φ))
  have hi : Integrable φ volume := hp.integrable_of_hasCompactSupport hc
  have hl := (he.const_div_atTop (2:ℝ)).mul_const (∫ z, ‖φ z‖)
  rw [zero_mul] at hl
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    fun _ => norm_nonneg _) ?_ hl)
  filter_upwards [he.eventually (eventually_gt_atTop (max 0 (2*C)))] with s hs
  have hs₀ := (lt_of_le_of_lt (le_max_left _ _) hs)
  have hs₂ := (lt_of_le_of_lt (le_max_right _ _) hs)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul _) (.of_forall fun z => ?_)
  rw [norm_mul]
  by_cases hz : φ z = 0
  · simp [hz]
  have h₁ := hC z (subset_tsupport _ hz)
  have h₂ := norm_sub_norm_le (γ s) z
  rw [norm_sub_rev] at h₂
  have hn : 0 < ‖z-γ s‖ := by linarith
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_div,norm_one,div_le_div_iff₀ hn hs₀]
  linarith

end HeunSpectralTrees.Energy
