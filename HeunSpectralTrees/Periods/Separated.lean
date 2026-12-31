module

public import HeunSpectralTrees.Periods.EdgeSelection
public import HeunSpectralTrees.Periods.VerticalQuartic
public import HeunSpectralTrees.Main.RayPair
import Mathlib.Tactic.Ring

/-! # Edge identification and the vertical example after separation -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {E : Set ℂ}

/-- An ordinary point is specified purely in terms of the metric. -/
def ordinaryPoint (k : ℕ) (Q : ℂ[X]) (t : ℂ) : Prop :=
  Q.eval t ≠ 0 ∧ IsTie k Q t ∧
  ∀ γ δ η, IsShortestRay k Q t γ → IsShortestRay k Q t δ → IsShortestRay k Q t η →
    γ ≠ δ → η = γ ∨ η = δ

theorem pair_exists (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (h : ordinaryPoint k Q t) :
    ∃ γ δ, PairAt k Q t γ δ := by
  obtain ⟨ht,⟨γ,δ,hγ,hδ,hn⟩,hu⟩ := h
  exact ⟨γ,δ,ht,hγ,hδ,fun η hη => hu _ _ _ hγ hδ hη hn,
    Energy.distinct_rayMoment hγ hδ hk hd hQ hm ht hn⟩

theorem rotation_on_edge (hd : Q.natDegree = 4) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < 3)
    (he : ∀ t ∈ E, ordinaryPoint 3 Q t) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ b : ℂ, ‖b‖ = 1 → b ∉ D →
      (b * ·) '' E ⊆ spectralTree 3 (Q.scaleRoots b) ∧
      (rotationLocus 3 Q b E).Countable :=
  ordinary_rotation hd hQ hm fun _ ht => pair_exists (by decide) hd hQ hm (he _ ht)

theorem quartic_arm_period {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    let Q := (X^4 + C I*X : ℂ[X])
    let t := I*x
    ∃ γ δ, IsShortestRay 3 Q t γ ∧ IsShortestRay 3 Q t δ ∧ γ ≠ δ ∧
      ∀ᶠ (r : ℝ) in 𝓝[>] 0, ∀ᶠ R in atTop, ∃ G F H J : ℂ → ℂ,
        let A := rayAction 3 Q t γ r R G F - rayAction 3 Q t δ r R H J
        let C := rayC 3 Q t γ r R G F - rayC 3 Q t δ r R H J
        (A t).re = 0 ∧ (C t).im = 0 ∧ (C t).re ≠ 0 ∧
        AnalyticAt ℂ A t ∧ AnalyticAt ℂ C t ∧
        ∀ᶠ s in 𝓝 t, HasDerivAt A (-C s) s ∧ pfOperator 3 Q C s = 0 := by
  intro Q t
  let P := (X^4-X : ℂ[X])
  have hd : P.natDegree = 3+1 :=
    (natDegree_sub_eq_left_of_natDegree_lt (by simp)).trans (by simp)
  have hp : P.Monic := (monic_X_pow 4).sub_of_left (by simp)
  have h₀ : P.scaleRoots I = Q := quartic_rotation
  have hQ : Q.Monic := by rw [← h₀]; exact (monic_scaleRoots_iff I).mpr hp
  have hd' : Q.natDegree = 3+1 := by rw [← h₀,natDegree_scaleRoots,hd]
  have hm : ∀ z, Q.rootMultiplicity z < 3 := by
    intro z
    rw [← h₀,← mul_inv_cancel_left₀ I_ne_zero z,rootMultiplicity_scaleRoots P
      (show IsLeftRegular I from fun _ _ h => mul_left_cancel₀ I_ne_zero h)]
    exact arm_multiplicity (by decide) rfl hp _
  obtain ⟨ht,γ,δ,hγ,hδ,hn,hi⟩ := quartic_arm_moments hx
  have he := Energy.distinct_rayMoment hγ hδ (by decide) hd' hQ hm ht hn
  refine ⟨γ,δ,hγ,hδ,hn,?_⟩
  filter_upwards [shortest_period_difference hγ hδ (by decide) hd' hQ hm ht] with r hr
  filter_upwards [hr] with R hR
  obtain ⟨G,F,H,J,ha,hc,hz,heq,hu⟩ := hR
  refine ⟨G,F,H,J,hz,?_,?_,ha,hc,hu⟩
  · rw [heq]
    simp [mul_im,hi]
  · have hr' := fun h => he (sub_eq_zero.mp (Complex.ext h hi))
    rw [heq]
    simp [mul_re]
    simpa only [sub_re,zero_re] using hr'

end HeunSpectralTrees.Periods
