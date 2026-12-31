module

public import HeunSpectralTrees.Main.ArmInverse

/-! # Each oriented edge starts in a uniquely determined arm -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter MeasureTheory Polynomial
open scoped Topology Function
variable {k : ℕ} {Q : ℂ[X]} {μ : Measure ℂ} {V : Set ℂ}
  {G : ∀ v : V, Chart k Q μ v.val}

theorem single_window {ι : Type*} {s t : Set ℂ} {U : ι → Set ℂ}
    (hc : IsPreconnected s) (hn : s.Nonempty) (ho : ∀ i, relWindow (U i) t)
    (hd : Pairwise (Disjoint on U)) (h : s ⊆ ⋃ i, U i) :
    ∃ i, s ⊆ U i := by
  classical
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h hx)
  let W := ⋃ j : {j // j ≠ i}, U j.val
  choose A hA he using ho
  have hw : relWindow W t := by
    refine ⟨⋃ j : {j // j ≠ i}, A j.val,isOpen_iUnion (fun _ ↦ hA _),?_⟩
    rw [iUnion_inter]
    exact iUnion_congr (fun _ ↦ he _)
  refine ⟨i,subwindow hc ⟨A i,hA i,he i⟩ hw ?_ ?_ ⟨x,hx,hi⟩⟩
  · intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h hy)
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    exact Or.inr (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
  · exact disjoint_iUnion_right.mpr fun j ↦ hd j.property.symm

abbrev Branches (G : ∀ v : V, Chart k Q μ v.val) := Σ v, Fin (G v).d

def strip (G : ∀ v : V, Chart k Q μ v.val) (b : Branches G) :=
  (G b.1).z b.2 '' Ioo 0 (G b.1).R

def Tracks (G : ∀ v : V, Chart k Q μ v.val)
    (f : Flag k Q μ V) (b : Branches G) : Prop :=
  f.base = b.1 ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), f.path.z x ∈ strip G b

theorem exists_track (G : ∀ v : V, Chart k Q μ v.val) (f : Flag k Q μ V) :
    ∃ b, Tracks G f b := by
  let g := G f.base
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), f.path.z x ∈ ⋃ i, g.z i '' Ioo 0 g.R := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
      f.path.tends.eventually (g.star.covers g.R g.cut)] with x hx hw
    exact mem_iUnion.mpr (hw (f.subset hx).1 (fun h ↦ (f.subset hx).2 (h.symm ▸ f.base.property)))
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (he.and (Ioo_mem_nhdsGT zero_lt_one))
  have hc := isPreconnected_Ioo.image (s := Ioo 0 r) f.path.z
    (f.path.cont.mono (fun x hx ↦ Ioo_subset_Icc_self (hsub hx).2))
  have hd : Pairwise (Disjoint on (fun i ↦ g.z i '' Ioo 0 g.R)) := by
    intro i j hij
    have h : Ioo 0 g.R ⊆ Ioo 0 g.r := Ioo_subset_Ioo le_rfl g.cut.2.le
    exact (g.star.disjoint hij).mono (image_mono h) (image_mono h)
  obtain ⟨i,hi⟩ := single_window hc ((nonempty_Ioo.mpr hr).image _)
    (fun i ↦ g.window i _ _ le_rfl g.cut.1 le_rfl) hd
    (by rintro _ ⟨x,hx,rfl⟩; exact (hsub hx).1)
  exact ⟨⟨f.base,i⟩,rfl,eventually_of_mem (Ioo_mem_nhdsGT hr) (fun x hx ↦ hi ⟨x,hx,rfl⟩)⟩

theorem Tracks.unique {f : Flag k Q μ V} {b c : Branches G}
    (hb : Tracks G f b) (hc : Tracks G f c) : b = c := by
  rcases b with ⟨v,i⟩
  rcases c with ⟨w,j⟩
  have hv : v = w := hb.1.symm.trans hc.1
  subst w
  obtain ⟨x,hx,hy⟩ := (hb.2.and hc.2).exists
  have hh : Ioo 0 (G v).R ⊆ Ioo 0 (G v).r :=
    Ioo_subset_Ioo le_rfl (G v).cut.2.le
  have hij : i = j := by
    by_contra h
    exact disjoint_left.mp ((G v).star.disjoint h) (image_mono hh hx) (image_mono hh hy)
  rw [hij]

end HeunSpectralTrees.Planar
