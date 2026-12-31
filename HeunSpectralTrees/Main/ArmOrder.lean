module

public import HeunSpectralTrees.Main.ArmMeet

/-! # All and only the local arms occur as edge incidences -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter MeasureTheory Polynomial
open scoped Topology Function
variable {k : ℕ} {Q : ℂ[X]} {μ : Measure ℂ} {V : Set ℂ}
  {G : ∀ v : V, Chart k Q μ v.val} {f : Flag k Q μ V} {b : Branches G}

theorem Chart.tends {p : ℂ} (g : Chart k Q μ p) (i : Fin g.d) :
    Tendsto (g.z i) (𝓝[>] 0) (𝓝 p) := by
  have h : ContinuousWithinAt (g.z i) (Ioi 0) 0 :=
    (g.star.continuous i 0 ⟨le_rfl,g.star.radius_pos⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsGT g.star.radius_pos) Ioo_subset_Ico_self)
  change Tendsto _ _ (𝓝 (g.z i 0)) at h
  rw [g.star.start] at h
  exact h

theorem Subdivision.meets (D : Subdivision k Q μ V) (b : Branches G) :
    ∃ f : Flag k Q μ V, f.base = b.1 ∧
      ∀ᶠ x in 𝓝[>] (0:ℝ), (G b.1).z b.2 x ∈ f.pathSet.val := by
  let g := G b.1
  obtain ⟨r,hr,hd⟩ := g.clean D.finite
  have ht := g.tends b.2
  obtain ⟨hp,hs⟩ := g.short_segment b.2 hr (hd _)
  obtain ⟨x,hx⟩ := (nonempty_Ioo.mpr hr.1).image (g.z b.2)
  obtain ⟨s,hxs⟩ := D.covered x (hs hx)
  have he := (edge s).maximal hp hs ⟨x,hx,hxs⟩
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), g.z b.2 x ∈ s.val :=
    eventually_of_mem (Ioo_mem_nhdsGT hr.1) (fun x hx ↦ he ⟨x,hx,rfl⟩)
  have hlim := mem_closure_of_tendsto ht hh
  rcases (edge_endpoint s b.1).mp hlim with h|h
  · exact ⟨Sum.inl s,h.symm,hh⟩
  · exact ⟨Sum.inr s,h.symm,hh⟩

theorem Subdivision.surjective (D : Subdivision k Q μ V) (b : Branches G) :
    ∃ f, Tracks G f b := by
  obtain ⟨f,hv,hf⟩ := D.meets b
  have hx : ∀ᶠ x in 𝓝[>] (0:ℝ), (G b.1).z b.2 x ∈ f.path.z '' Ioo 0 1 := by
    rw [f.path.arc]
    exact hf
  obtain ⟨u,hu,he⟩ := lift_near_start zero_lt_one f.path.cont f.path.inj
    (f.path.first.trans (congrArg Subtype.val hv)) ((G b.1).tends b.2) hx
  obtain ⟨c,hc⟩ := exists_track G f
  have hbc : b = c := by
    have h₀ := hv.symm.trans hc.1
    rcases b with ⟨v,i⟩
    rcases c with ⟨w,j⟩
    change v = w at h₀
    subst w
    obtain ⟨x,hx,hy,hz⟩ := (he.and ((hu.eventually hc.2).and
      (Ioo_mem_nhdsGT (G v).cut.1))).exists
    have hh : Ioo 0 (G v).R ⊆ Ioo 0 (G v).r :=
      Ioo_subset_Ioo le_rfl (G v).cut.2.le
    have hij : i = j := by
      by_contra h
      exact disjoint_left.mp ((G v).star.disjoint h)
        ⟨x,hh hz,hx.2.symm⟩ (image_mono hh hy)
    rw [hij]
  exact ⟨f,hbc.symm ▸ hc⟩

def track (G : ∀ v : V, Chart k Q μ v.val) (f : Flag k Q μ V) : Branches G :=
  Classical.choose (exists_track G f)

theorem tracks (G : ∀ v : V, Chart k Q μ v.val) (f : Flag k Q μ V) :
    Tracks G f (track G f) := Classical.choose_spec (exists_track G f)

def Subdivision.order (D : Subdivision k Q μ V)
    (G : ∀ v : V, Chart k Q μ v.val) : Flag k Q μ V ≃ Branches G :=
  Equiv.ofBijective (track G)
    ⟨fun f f' h ↦ Tracks.injective D.finite (tracks G f) (h.symm ▸ tracks G f'),
      fun b ↦ by
        obtain ⟨f,hf⟩ := D.surjective b
        exact ⟨f,(tracks G f).unique hf⟩⟩

theorem Subdivision.finite_edges (D : Subdivision k Q μ V)
    (G : ∀ v : V, Chart k Q μ v.val) : Finite (edgeSet k Q μ V) := by
  have : Finite V := D.finite
  have : Finite (Flag k Q μ V) := Finite.of_equiv _ (D.order G).symm
  exact Finite.of_injective (Sum.inl : edgeSet k Q μ V → Flag k Q μ V) Sum.inl_injective

end HeunSpectralTrees.Planar
