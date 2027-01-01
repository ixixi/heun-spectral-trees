module

public import HeunSpectralTrees.Finite.PhysicalPair

@[expose] public section

/-! # The local models persist under real-axis gluing -/

namespace HeunSpectralTrees.Finite

open High.Strip Set Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}

theorem models_of_charts {V : Set ℂ} {A B : ℂ → ℂ} (h : Models k (closure V \ {0}) A)
    (h₀ : ∀ w ∈ V, w ≠ 0) (he : EqOn B A (closure V)) : Models k V B := by
  have hv : V ⊆ closure V \ {0} := fun _ hw => ⟨subset_closure hw,h₀ _ hw⟩
  obtain ⟨G,hG,hg⟩ := h.apex
  obtain ⟨K,hK,hf⟩ := h.cylinder
  refine ⟨⟨G,hG,?_⟩,⟨K,hK,?_⟩⟩
  · filter_upwards [hg.filter_mono (nhdsWithin_mono _ hv),self_mem_nhdsWithin] with w hw hw'
    exact (he (subset_closure hw')).trans hw
  have hh : endOf V atTop ≤ endOf (closure V \ {0}) atTop :=
    inf_le_inf_left _ (principal_mono.mpr hv)
  filter_upwards [hf.filter_mono hh,along_mem V atTop] with w hw hw'
  exact (he (subset_closure hw')).trans hw

theorem Cycle.models (d : Cycle Γ) (h : Fan X Γ) (i : Fin (k+1)) :
    Models k (H k (radii Γ i)) (d.near i) ∧
      Models k (conj '' H k (radii Γ i)) (d.near (i+1)) := by
  refine ⟨models_of_charts (d i).first.ends ?_ (fun _ => d.near_A h i),
    models_of_charts (d i).second.ends ?_ (fun _ => d.near_B i)⟩
  · exact fun _ hw e => hw.1.ne' (by rw [e,Complex.zero_im])
  rintro _ ⟨w,hw,rfl⟩ e
  have he : w = 0 := by simpa using e
  exact hw.1.ne' (by rw [he,Complex.zero_im])

end
end HeunSpectralTrees.Finite
