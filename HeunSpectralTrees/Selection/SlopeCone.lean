module

public import HeunSpectralTrees.Selection.SlopeIndicator
public import HeunSpectralTrees.Selection.RealTest
public import HeunSpectralTrees.Selection.SmoothSlope

/-!
# Indicators increase in the slope cone
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric

namespace HeunSpectralTrees.Selection

variable {F : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {v a : ℂ} {R : ℝ} {U A : Set ℂ}

/-- Directions in which a is a maximizing slope. -/
def slopeCone (A : Set ℂ) (a : ℂ) : Set ℂ := {v | ∀ w ∈ A, (v*(w-a)).re ≤ 0}

def slopeIndicator (F : ℂ → ℂ) (a : ℂ) (z : ℂ) : ℝ := if F z = a then 1 else 0

theorem locallyIntegrable_slopeIndicator (hF : Measurable F) (a : ℂ) :
    LocallyIntegrable (slopeIndicator F a) volume := by
  have he : slopeIndicator F a = {z | F z = a}.indicator (fun _ ↦ (1:ℝ)) := by
    ext z; simp [slopeIndicator,Set.indicator]
  rw [he]
  exact (locallyIntegrable_const _).indicator (measurableSet_eq_fun hF measurable_const)

theorem increasing_slopeIndicator (hA : A.Finite) (hv : v ≠ 0) (hcone : v ∈ slopeCone A a)
    (hF : Measurable F) (hvalues : ∀ᵐ z ∂volume, z ∈ U → F z ∈ A)
    (hmeas : ∀ i, Measurable (G i))
    (hd : ∀ i, ∀ z ∈ U, ContDiffAt ℝ 1 (G i) z)
    (hcut : ∀ i, ∀ z ∈ U, (v*(G i z-a)).re ≤ 0)
    (hbar : ∀ i, ∀ z ∈ U, ∃ b : ℝ, 0 ≤ b ∧ barDiff (G i) z 1 = b)
    (hbd : ∀ i, ∀ z ∈ U, ‖G i z‖ ≤ R)
    (ht : ∀ᵐ z ∂volume, z ∈ U → Tendsto (fun i ↦ G i z) atTop (𝓝 (F z))) :
    IncreasingIn (slopeIndicator F a) v U := by
  intro p hc hp hn hs
  refine real_test_of_complex hc hp (locallyIntegrable_slopeIndicator hF a) ?_
  let φ := fun z ↦ (p z:ℂ)
  have hφ := contDiff_ofReal_test hp
  have hφc : HasCompactSupport φ := by
    rw [HasCompactSupport,tsupport_ofReal_test]
    exact hc
  have hφs : tsupport φ ⊆ U := by rw [tsupport_ofReal_test]; exact hs
  have hφn : ∀ z, ∃ b : ℝ, 0 ≤ b ∧ φ z = b := fun z ↦ ⟨p z,hn z,rfl⟩
  have h := slope_indicator_test hA hv hcone hφc hφ hF
    (hvalues.mono fun _ hz h ↦ hz (hφs h)) fun m ↦ slopeLog_test_limit m hφc hφ hφn hmeas
      (fun i z h ↦ hd i z (hφs h)) (fun i z h ↦ hcut i z (hφs h))
      (fun i z h ↦ hbar i z (hφs h)) (fun i z h ↦ hbd i z (hφs h))
      (ht.mono fun _ hz h ↦ hz (hφs h))
  simpa only [slopeIndicator, apply_ite Complex.ofReal, Complex.ofReal_one,Complex.ofReal_zero]
    using h

end HeunSpectralTrees.Selection
