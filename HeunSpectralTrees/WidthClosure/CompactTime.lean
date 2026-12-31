module

public import HeunSpectralTrees.Geometry.TerminalDirection
public import HeunSpectralTrees.Geometry.Sample

/-! # Compactifying pairs of nonnegative times in the moving-ray argument -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry

variable {ι : Type*} {u : Ultrafilter ι}

/-- A nonnegative time has either a finite limit or limit infinity on an ultrafilter. -/
theorem time_dichotomy {s : ι → ℝ} (h : ∀ᶠ i in (u : Filter ι), 0 ≤ s i) :
    (∃ a ∈ Ici (0 : ℝ), Tendsto s (u : Filter ι) (𝓝 a)) ∨
    Tendsto s (u : Filter ι) atTop := by
  by_cases ht : Tendsto s (u : Filter ι) atTop
  · exact Or.inr ht
  rw [tendsto_atTop,not_forall] at ht
  obtain ⟨b,hb⟩ := ht
  have h' := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hb)
  have hu : (Ultrafilter.map s u : Filter ℝ) ≤ 𝓟 (Icc 0 b) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact (h.and h').mono (fun i hi => ⟨hi.1,le_of_not_ge hi.2⟩)
  obtain ⟨a,ha,h₁⟩ := isCompact_Icc.ultrafilter_le_nhds _ hu
  exact Or.inl ⟨a,ha.1,h₁⟩

theorem all_time_pairs {D : Type*} [TopologicalSpace D] (p : D)
    (P : D → ℝ → ℝ → Prop)
    (h : ∀ u : Ultrafilter (D × ℝ × ℝ),
      Tendsto Prod.fst (u : Filter (D × ℝ × ℝ)) (𝓝 p) →
      (∀ᶠ i in (u : Filter (D × ℝ × ℝ)), ¬ P i.1 i.2.1 i.2.2) → False) :
    ∀ᶠ d in 𝓝 p, ∀ s t, P d s t := by
  have he : ∀ᶠ i in comap (Prod.fst : D × ℝ × ℝ → D) (𝓝 p), P i.1 i.2.1 i.2.2 := by
    by_contra he
    obtain ⟨v,hv⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp (not_eventually.mp he))
    exact h v (map_le_iff_le_comap.mpr (le_trans hv inf_le_left))
      (le_principal_iff.mp (le_trans hv inf_le_right))
  exact (eventually_comap.mp he).mono fun d hd s t => hd (d,s,t) rfl

end HeunSpectralTrees.WidthClosure
