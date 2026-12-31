module

public import HeunSpectralTrees.Main.ArmCover

/-! # Cutting a chart at all marked vertices -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter MeasureTheory Polynomial
open scoped Topology Function
variable {k : ℕ} {Q : ℂ[X]} {ξ : ℂ} {μ : Measure ℂ} {V s t : Set ℂ}

def Chart.marks (g : Chart k Q μ ξ) (V : Set ℂ) (i : Fin g.d) : Set ℝ :=
  Icc 0 g.R ∩ (g.z i ⁻¹' V)

theorem Chart.marks_finite (g : Chart k Q μ ξ) (hV : V.Finite) (i : Fin g.d) :
    (g.marks V i).Finite := by
  refine Finite.of_finite_image (f := g.z i) (hV.subset ?_) ((g.star.injective i).mono ?_)
  · rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  · exact fun _ hx ↦ ⟨hx.1.1,hx.1.2.trans_lt g.cut.2⟩

structure Piece (k : ℕ) (Q : ℂ[X]) (μ : Measure ℂ) (V s : Set ℂ) where
  center : ℂ
  g : Chart k Q μ center
  i : Fin g.d
  a : ℝ
  b : ℝ
  ha : a ∈ g.marks V i
  hb : b ∈ g.marks V i
  hab : a < b
  avoid : Disjoint s V
  arc : s = g.z i '' Ioo a b

theorem Chart.split_at (g : Chart k Q μ ξ) (hV : V.Finite) (h : g.ends ⊆ V)
    {x : ℂ} (hx : x ∈ g.cover) (ht : x ∈ spectralTree k Q) (hn : x ∉ V) :
    ∃ s, x ∈ s ∧ ∃ (e : Piece k Q μ V s), e.center = ξ := by
  obtain ⟨i,u,hu,rfl⟩ := (interior_subset hx) ht (fun he ↦ hn (he.symm ▸ h (Or.inl rfl)))
  have h₀ : 0 ∈ g.marks V i := ⟨⟨le_rfl,g.cut.1.le⟩,
    show g.z i 0 ∈ V from (g.star.start i).symm ▸ h (Or.inl rfl)⟩
  have h₁ : g.R ∈ g.marks V i := ⟨⟨g.cut.1.le,le_rfl⟩,h (Or.inr ⟨i,rfl⟩)⟩
  have hf := g.marks_finite hV i
  obtain ⟨a,⟨ha,hau⟩,ham⟩ := (hf.inter_of_left (Iio u)).isCompact.exists_isMaxOn
    ⟨0,h₀,hu.1⟩ continuousOn_id
  obtain ⟨b,⟨hb,hub⟩,hbm⟩ := (hf.inter_of_left (Ioi u)).isCompact.exists_isMinOn
    ⟨g.R,h₁,hu.2⟩ continuousOn_id
  have hau' : a < u := hau
  have hub' : u < b := hub
  refine ⟨g.z i '' Ioo a b,⟨u,⟨hau',hub'⟩,rfl⟩,
    ⟨ξ,g,i,a,b,ha,hb,hau'.trans hub',?_,rfl⟩,rfl⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨y,hy,rfl⟩ hv
  have hm : y ∈ g.marks V i := ⟨⟨ha.1.1.trans hy.1.le,hy.2.le.trans hb.1.2⟩,hv⟩
  rcases lt_trichotomy y u with h|rfl|h
  · exact hy.1.not_ge (ham ⟨hm,h⟩)
  · exact hn hv
  · exact hy.2.not_ge (hbm ⟨hm,h⟩)

theorem Piece.nonempty (e : Piece k Q μ V s) : s.Nonempty := by
  rw [e.arc]
  exact (nonempty_Ioo.mpr e.hab).image _

theorem Piece.window (e : Piece k Q μ V s) : relWindow s (spectralTree k Q) := by
  rw [e.arc]
  exact e.g.window _ _ _ e.ha.1.1 e.hab e.hb.1.2

theorem Piece.continuous (e : Piece k Q μ V s) :
    ContinuousOn (e.g.z e.i) (Icc e.a e.b) :=
  (e.g.star.continuous e.i).mono (fun _ hx ↦
    ⟨e.ha.1.1.trans hx.1,(hx.2.trans e.hb.1.2).trans_lt e.g.cut.2⟩)

theorem Piece.connected (e : Piece k Q μ V s) : IsPreconnected s := by
  rw [e.arc]
  exact isPreconnected_Ioo.image _ (e.continuous.mono Ioo_subset_Icc_self)

theorem Piece.closure (e : Piece k Q μ V s) :
    _root_.closure s = e.g.z e.i '' Icc e.a e.b := by
  conv => lhs; rw [e.arc]
  refine Subset.antisymm (closure_minimal (image_mono Ioo_subset_Icc_self)
    (isCompact_Icc.image_of_continuousOn e.continuous).isClosed) ?_
  have hc : ContinuousOn (e.g.z e.i) (_root_.closure (Ioo e.a e.b)) := by
    rw [closure_Ioo e.hab.ne]
    exact e.continuous
  simpa only [closure_Ioo e.hab.ne] using hc.image_closure

end HeunSpectralTrees.Planar
