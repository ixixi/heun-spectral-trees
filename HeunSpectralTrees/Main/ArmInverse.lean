module

public import HeunSpectralTrees.Main.ArmEnds

/-! # Comparison of two parameters tending to a common vertex -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter MeasureTheory Polynomial
open scoped Topology Function
variable {p : ℂ} {r : ℝ} {z w : ℝ → ℂ}

theorem lift_near_start (hr : 0 < r) (hc : ContinuousOn z (Icc 0 r))
    (hi : InjOn z (Icc 0 r)) (h₀ : z 0 = p)
    (hw : Tendsto w (𝓝[>] 0) (𝓝 p))
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), w x ∈ z '' Ioo 0 r) :
    ∃ u : ℝ → ℝ, Tendsto u (𝓝[>] 0) (𝓝[>] 0) ∧
      ∀ᶠ x in 𝓝[>] (0:ℝ), u x ∈ Ioo 0 r ∧ z (u x) = w x := by
  classical
  have hh (x : ℝ) : ∃ y, w x ∈ z '' Ioo 0 r → y ∈ Ioo 0 r ∧ z y = w x := by
    by_cases hx : w x ∈ z '' Ioo 0 r
    · obtain ⟨y,hy,he⟩ := hx
      exact ⟨y,fun _ ↦ ⟨hy,he⟩⟩
    · exact ⟨0,fun h ↦ (hx h).elim⟩
  choose u hu using hh
  have hf := he.mono hu
  refine ⟨u,tendsto_nhdsWithin_iff.mpr ⟨?_,hf.mono (fun _ h ↦ h.1.1)⟩,hf⟩
  apply tendsto_order.mpr
  refine ⟨fun x hx ↦ hf.mono (fun _ h ↦ hx.trans h.1.1),?_⟩
  intro y hy
  have hK := isCompact_Icc.image_of_continuousOn
    (hc.mono (show Icc y r ⊆ Icc 0 r from fun _ h ↦ ⟨hy.le.trans h.1,h.2⟩))
  have hn : p ∉ z '' Icc y r := by
    rintro ⟨t,ht,h⟩
    exact (hy.trans_le ht.1).ne
      (hi ⟨le_rfl,hr.le⟩ ⟨hy.le.trans ht.1,ht.2⟩ (h₀.trans h.symm))
  filter_upwards [hf,hw.eventually (hK.isClosed.isOpen_compl.mem_nhds hn)] with x hx he
  exact lt_of_not_ge (fun h ↦ he ⟨u x,⟨h,hx.1.2.le⟩,hx.2⟩)

theorem limit_of_ordered_gaps {a b : ℝ} {g h : ℝ → ℝ}
    (ha : Tendsto g (𝓝[>] 0) (𝓝 a)) (hb : Tendsto h (𝓝[>] 0) (𝓝 b))
    (hc : ∀ᶠ x in 𝓝[>] (0:ℝ), g x < a ∧ h x ≤ b ∧ (g x = h x ∨ g x = 1 - h x)) :
    a = b := by
  by_contra hn
  have he : g =ᶠ[𝓝[>] 0] fun x ↦ 1 - h x := by
    filter_upwards [hc,(ha.sub hb).eventually_ne (sub_ne_zero.mpr hn)] with x hx hy
    exact hx.2.2.resolve_left (sub_ne_zero.mp hy)
  have hd := tendsto_nhds_unique (ha.congr' he) (tendsto_const_nhds.sub hb)
  obtain ⟨x,hx,hy⟩ := (hc.and he).exists
  linarith [hx.1,hx.2.1]

end HeunSpectralTrees.Planar
