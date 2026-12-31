module

public import HeunSpectralTrees.Main.FluxLaw

/-! # Relatively open coordinate windows along a finite star -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Selection Polynomial Set Filter MeasureTheory Metric
open scoped Topology Function
variable {k d : ℕ} {Q : ℂ[X]} {ξ : ℂ} {z : Fin d → ℝ → ℂ}
    {θ : ℕ → ℝ} {r : ℝ}

def relWindow (s t : Set ℂ) : Prop := ∃ U, IsOpen U ∧ s = U ∩ t

theorem ArmChart.mem (h : ArmChart k Q ξ d r z θ) (i : Fin d)
    {x : ℝ} (hx : x ∈ Ioo 0 r) : z i x ∈ spectralTree k Q := by
  obtain ⟨_,_,hp,_⟩ := h.pairs i
  exact (hp x hx).mem

theorem ArmChart.ne (h : ArmChart k Q ξ d r z θ) (i : Fin d)
    {x : ℝ} (hx : x ∈ Ioo 0 r) : z i x ≠ ξ := by
  rw [← h.start i]
  exact fun e ↦ hx.1.ne' (h.injective i ⟨hx.1.le,hx.2⟩ ⟨le_rfl,h.radius_pos⟩ e)

theorem ArmChart.avoid (h : ArmChart k Q ξ d r z θ)
    {U : Set ℂ} (hu : U ∈ 𝓝 ξ) :
    ∃ s ∈ Ioo (0:ℝ) r, ∀ i, ∀ x ∈ Icc (0:ℝ) s, z i x ∈ U := by
  have hh : ∀ᶠ x in 𝓝[≥] (0:ℝ), x < r ∧ ∀ i, z i x ∈ U := by
    apply (eventually_lt_nhds h.radius_pos |>.filter_mono nhdsWithin_le_nhds).and

    refine eventually_all.mpr fun i ↦ ?_
    have hc : ContinuousWithinAt (z i) (Ici 0) 0 :=
      (h.continuous i 0 ⟨le_rfl,h.radius_pos⟩).mono_of_mem_nhdsWithin
        (Ico_mem_nhdsGE h.radius_pos)
    rw [← h.start i] at hu
    exact hc hu
  obtain ⟨s,hs,hf⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (nhdsWithin_mono (0:ℝ) Ioi_subset_Ici_self hh)
  refine ⟨s,⟨hs,(hf (right_mem_Ioc.mpr hs)).1⟩,?_⟩
  intro i x hx
  rcases hx.1.eq_or_lt with h | h
  · rw [← h,ArmChart.start ‹ArmChart k Q ξ d r z θ›]
    exact mem_of_mem_nhds hu
  · exact (hf ⟨h,hx.2⟩).2 i

theorem ArmChart.open_small (h : ArmChart k Q ξ d r z θ) :
    ∃ s ∈ Ioo (0:ℝ) r, ∀ i a b, 0 ≤ a → a < b → b ≤ s →
      relWindow (z i '' Ioo a b) (spectralTree k Q) := by
  classical
  obtain ⟨R,hR⟩ := nonempty_Ioo.mpr h.radius_pos
  obtain ⟨U,hu,hg⟩ := eventually_iff_exists_mem.mp (h.covers R hR)
  obtain ⟨V,hvu,hv,hξ⟩ := _root_.mem_nhds_iff.mp hu
  obtain ⟨s,hs,hf⟩ := h.avoid (hv.mem_nhds hξ)
  let c := min s R
  have hcs : c ≤ s := min_le_left _ _
  have hcr : c ≤ R := min_le_right _ _
  refine ⟨c,⟨lt_min hs.1 hR.1,hcs.trans_lt hs.2⟩,?_⟩
  intro i a b ha hab hb
  let A (j : Fin d) := if i = j then Ioo a b else ∅
  let K := ⋃ j, z j '' (Icc 0 R \ A j)

  have hK : IsCompact K := by
    apply isCompact_iUnion
    intro j
    have hA : IsOpen (A j) := by unfold A; split <;> simp [isOpen_Ioo]
    exact (isCompact_Icc.diff hA).image_of_continuousOn
      ((h.continuous j).mono (fun x hx ↦ ⟨hx.1.1,hx.1.2.trans_lt hR.2⟩))
  have h₀ : ξ ∈ K := mem_iUnion.mpr ⟨i,0,⟨⟨le_rfl,hR.1.le⟩,by
    simp [A,not_lt.mpr ha]⟩,h.start i⟩
  refine ⟨V \ K,hv.sdiff hK.isClosed,?_⟩
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hx₀ := ha.trans_lt hx.1
    have hxr := hx.2.le.trans (hb.trans hcr)
    have hxr' := hxr.trans_lt hR.2
    refine ⟨⟨hf i x ⟨hx₀.le,hx.2.le.trans (hb.trans hcs)⟩,?_⟩,h.mem i ⟨hx₀,hxr'⟩⟩
    intro hxi
    obtain ⟨j,y,⟨hy,hy'⟩,he⟩ := mem_iUnion.mp hxi
    rcases hy.1.eq_or_lt with hy₀|hy₀
    · rw [← hy₀,h.start] at he
      exact h.ne i ⟨hx₀,hxr'⟩ he.symm
    have hyr := hy.2.trans_lt hR.2
    by_cases hij : i = j
    · subst j
      have hyx := h.injective i ⟨hy₀.le,hyr⟩ ⟨hx₀.le,hxr'⟩ he
      exact hy' (by simpa [A,hyx] using hx)

    · exact Set.disjoint_left.mp (h.disjoint hij)
        ⟨x,⟨hx₀,hxr'⟩,rfl⟩ ⟨y,⟨hy₀,hyr⟩,he⟩
  · rintro ⟨⟨hp,hp'⟩,ht⟩
    obtain ⟨j,y,hy,rfl⟩ := hg p (hvu hp) ht (fun e ↦ hp' (e.symm ▸ h₀))
    have hy' : y ∈ A j := by
      by_contra hn
      exact hp' (mem_iUnion.mpr ⟨j,y,⟨⟨hy.1.le,hy.2.le⟩,hn⟩,rfl⟩)
    by_cases hij : i = j
    · subst j
      exact ⟨y,by simpa [A] using hy',rfl⟩
    · simp [A,hij] at hy'

end HeunSpectralTrees.Planar
