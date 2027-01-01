module

public import HeunSpectralTrees.LowRadial.AxesHull
public import HeunSpectralTrees.LowRadial.EdgeExtension

@[expose] public section

/-! # Sector charts supply the two traces of the Cauchy transform -/

namespace HeunSpectralTrees.LowRadial
open Set HeunSpectralTrees.LowContact.Hull HeunSpectralTrees.Finite.High.Strip
open scoped Real ComplexConjugate
noncomputable section

variable {k : ℕ} {A B : Fin (k+1) → ℂ → ℂ} {ℓ r : Fin (k+1) → ℝ}
    {γ : Fin (k+1) → ℝ → ℂ}

structure SeparatedSectors (k : ℕ) (r ℓ : Fin (k+1) → ℝ) (A B : Fin (k+1) → ℂ → ℂ)
    (γ : Fin (k+1) → ℝ → ℂ) : Prop extends SectorChain k r ℓ A B γ where
  upper_extension : ∀ j, EdgeExtension (H k (r j)) (apexTip k (ℓ j)) (A j)
  lower_extension : ∀ j, EdgeExtension (conj '' H k (r j)) (conj (apexTip k (ℓ j))) (B j)
  first_separate : ∀ j, ∀ a ∈ H k (r j), ∀ i, i ≠ j →
    ∀ w ∈ closure (H k (r i)), A i w ≠ A j a
  second_separate : ∀ j, ∀ a ∈ conj '' H k (r j), ∀ i, i ≠ j →
    ∀ w ∈ closure (conj '' H k (r i)), B i w ≠ B j a
  first_cross : ∀ j, ∀ a ∈ H k (r j), ∀ i,
    ∀ w ∈ closure (conj '' H k (r i)), B i w ≠ A j a
  second_cross : ∀ j, ∀ a ∈ conj '' H k (r j), ∀ i,
    ∀ w ∈ closure (H k (r i)), A i w ≠ B j a

theorem SeparatedSectors.traces (h : SeparatedSectors k r ℓ A B γ) : AxisTraces ℓ γ := by
  have he (j) := tip_chart h.order (h.lengths j) (h.height j)
  have hl (j) : W (conj (apexTip k (ℓ j))) = conj '' H k (r j) := by rw [W_lower,he j]
  have hp (j) := (h.toSectorChain.joined.rise j).ne'
  have hn (j) := (h.toSectorChain.joined.fall j).ne
  refine ⟨h.lengths, fun j => edge_continuous (hp j) (he j) (h.upper j).closed
    (h.first j),?_⟩
  intro j t ht
  let C := π / Real.sin (π/k)
  have hu (w) (hw : w ∈ H k (r j)) :
      axisField ℓ γ (A j w) = (C:ℂ) / deriv (A j) w := by
    rw [h.toSectorChain.on_upper hw (h.first_separate j w hw) (h.first_cross j w hw)]
    simp [C]
  have hv (w) (hw : w ∈ conj '' H k (r j)) :
      axisField ℓ γ (B j w) = (C:ℂ) / deriv (B j) w := by
    rw [h.toSectorChain.on_lower hw (h.second_separate j w hw) (h.second_cross j w hw)]
    simp [C]
  obtain ⟨U,hU⟩ := trace_of_edge (hp j) (he j) (h.first j) (h.upper_extension j) hu ht
  obtain ⟨V,hV⟩ := trace_of_edge (hn j) (hl j) (h.second j) (h.lower_extension j) hv ht
  exact ⟨_,_,U,V,hU,hV⟩

end
end HeunSpectralTrees.LowRadial
