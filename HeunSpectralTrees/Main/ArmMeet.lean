module

public import HeunSpectralTrees.Main.ArmTracks

/-! # A short initial segment identifies a unique incident edge -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter MeasureTheory Polynomial
open scoped Topology Function
variable {k : ℕ} {Q : ℂ[X]} {μ : Measure ℂ} {V : Set ℂ}
  {G : ∀ v : V, Chart k Q μ v.val} {f : Flag k Q μ V} {b : Branches G}

theorem Tracks.parameter (h : Tracks G f b) :
    ∃ u : ℝ → ℝ, Tendsto u (𝓝[>] 0) (𝓝[>] 0) ∧
      ∀ᶠ x in 𝓝[>] (0:ℝ), u x ∈ Ioo 0 (G b.1).R ∧
        (G b.1).z b.2 (u x) = f.path.z x := by
  let g := G b.1
  have hs : Icc 0 g.R ⊆ Ico 0 g.r := fun _ h ↦ ⟨h.1,h.2.trans_lt g.cut.2⟩
  exact lift_near_start g.cut.1 ((g.star.continuous b.2).mono hs)
    ((g.star.injective b.2).mono hs)
    ((g.star.start b.2).trans (congrArg Subtype.val h.1.symm)) f.path.tends h.2

theorem Chart.short_segment {p : ℂ} (g : Chart k Q μ p)
    (i : Fin g.d) {r : ℝ} (hr : r ∈ Ioc 0 g.R)
    (h : Disjoint (g.z i '' Ioo 0 r) V) :
    IsPreconnected (g.z i '' Ioo 0 r) ∧
    g.z i '' Ioo 0 r ⊆ spectralTree k Q \ V := by
  have hs : Ioo 0 r ⊆ Ioo 0 g.r := Ioo_subset_Ioo le_rfl (hr.2.trans_lt g.cut.2).le
  refine ⟨isPreconnected_Ioo.image _ ((g.star.continuous i).mono
    (hs.trans Ioo_subset_Ico_self)),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨g.star.mem i (hs hx),Set.disjoint_left.mp h ⟨x,hx,rfl⟩⟩

theorem Tracks.contains (h : Tracks G f b) {r : ℝ} (hr : r ∈ Ioc 0 (G b.1).R)
    (hd : Disjoint ((G b.1).z b.2 '' Ioo 0 r) V) :
    (G b.1).z b.2 '' Ioo 0 r ⊆ f.pathSet.val := by
  obtain ⟨u,hu,he⟩ := h.parameter
  obtain ⟨hp,hs⟩ := (G b.1).short_segment b.2 hr hd
  refine (edge f.pathSet).maximal hp hs ?_
  obtain ⟨x,hx,hx',hx''⟩ := (he.and ((hu.eventually (Ioo_mem_nhdsGT hr.1)).and
    (Ioo_mem_nhdsGT zero_lt_one))).exists
  exact ⟨f.path.z x,⟨u x,hx',hx.2⟩,f.path.arc.le ⟨x,hx'',rfl⟩⟩

theorem Tracks.injective (hV : V.Finite) {f' : Flag k Q μ V}
    (h : Tracks G f b) (h' : Tracks G f' b) : f = f' := by
  obtain ⟨r,hr,hd⟩ := (G b.1).clean hV
  obtain ⟨x,hx⟩ := (nonempty_Ioo.mpr hr.1).image ((G b.1).z b.2)
  exact Flag.ext (h.1.trans h'.1.symm) (Subtype.ext
    ((edge f.pathSet).eq_of_common (edge f'.pathSet)
      (h.contains hr (hd _) hx) (h'.contains hr (hd _) hx)))

end HeunSpectralTrees.Planar
