module

public import HeunSpectralTrees.Main.Translation
public import HeunSpectralTrees.Main.FrozenKernel
public import HeunSpectralTrees.Setup.Separation

/-! # Normalization by a chosen root for the frozen comparison -/
@[expose] public noncomputable section

namespace HeunSpectralTrees

open MeasureTheory ProbabilityTheory Polynomial Filter Topology Bornology
open scoped ENNReal

theorem pointMasses_map (s : Multiset ℂ) {f : ℂ → ℂ} (hf : Measurable f) :
    pointMasses (s.map f) = (pointMasses s).map f := by
  induction s using Multiset.induction_on with
  | empty => simp [pointMasses]
  | cons z s ih =>
    rw [Multiset.map_cons, pointMasses_cons, pointMasses_cons, Measure.map_add _ _ hf,
      Measure.map_dirac, ih]

namespace Operator

variable {k : ℕ} (A : Operator k) (a : ℂ) {μ : ProbabilityMeasure ℂ}

theorem translate_spectralMeasure {n : ℕ} (hn : A.lambda n ≠ 0) :
    (A.translate a).spectralMeasure n = (A.spectralMeasure n).map (· - a) := by
  apply Subtype.ext
  change ((n:ℝ≥0∞)+1)⁻¹ • pointMasses ((A.translate a).spectralRoots n) =
    Measure.map (· - a) (((n:ℝ≥0∞)+1)⁻¹ • pointMasses (A.spectralRoots n))
  have hm : Measurable (fun z : ℂ => z-a) := by fun_prop
  rw [translate_spectralRoots _ _ hn, pointMasses_map _ hm, Measure.map_smul _ hm.aemeasurable]

theorem translate_limit (hμ : Tendsto A.spectralMeasure atTop (𝓝 μ)) :
    Tendsto (A.translate a).spectralMeasure atTop (𝓝 (μ.map (· - a))) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
    (show Continuous (fun z : ℂ => z-a) by fun_prop)
  exact h.congr' (A.eventually_separated.mono fun _ hn =>
    (A.translate_spectralMeasure a hn.1).symm)

theorem normalized_frozen_comparison (hk : 1 < k) (ha : (A.Q k).IsRoot a)
    (hμ : Tendsto A.spectralMeasure atTop (𝓝 μ)) :
    ((A.translate a).Q k).IsRoot 0 ∧
    ∃ κ : Kernel ℝ ℂ, ∃ _h : IsMarkovKernel κ, FrozenLimits (A.translate a) κ ∧
      IsCompact (κ ∘ₘ mixingMeasure).support ∧
      ∀ z : ℂ, ¬ IsBounded (connectedComponentIn
        ((μ.map (· - a) : Measure ℂ).support ∪ (κ ∘ₘ mixingMeasure).support)ᶜ z) →
        Selection.logKernel (μ.map (· - a)) z = Selection.logKernel (κ ∘ₘ mixingMeasure) z := by
  exact ⟨A.translate_root a ha,(A.translate a).exists_comparison_average hk
    (A.translate_limit a hμ)⟩

/-- Whenever the full sequence converges at a parameter, every measurable
subsequence selection gives precisely that limit at this parameter. -/
theorem selection_agrees {τ : ℂ} {φ : ℕ → ℕ} {ν : ProbabilityMeasure ℂ}
    (hφ : Tendsto φ atTop atTop) (h : Tendsto (A.frozenMeasure τ ∘ φ) atTop (𝓝 ν))
    (hμ : Tendsto (A.frozenMeasure τ) atTop (𝓝 μ)) : ν = μ :=
  tendsto_nhds_unique h (hμ.comp hφ)

end Operator
end HeunSpectralTrees
