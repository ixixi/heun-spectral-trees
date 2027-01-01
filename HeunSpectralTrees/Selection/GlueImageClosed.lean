module

public import HeunSpectralTrees.Selection.GlueOneSector
public import HeunSpectralTrees.Finite.ModelImage

@[expose] public section

/-! # The image of each closed half-strip is closed in the plane -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

def modelDomain (k : ℕ) (L : ℝ) := ⋃ i : Bool, modelMap k L i '' modelSide k L i

theorem Developed.closed_image (hp : Developed k 0 a Γ G P) (h : AdjacentPair ξ 0 Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) 0 a (pairSector Γ) B G) (i : Bool) :
    IsClosed (physical k Γ P i '' closure (modelHalf k (seamWidth Γ) i)) := by
  let D := closure (modelHalf k (seamWidth Γ) i)
  let A := physical k Γ P i
  have hsub : A '' D ⊆ closure (pairSector Γ) := image_subset_iff.mpr
    (fun _ hx ↦ (hp.physical_closed h hd hx).1)
  apply isClosed_of_closure_subset
  intro z hz
  have hx := closure_minimal hsub isClosed_closure hz
  have ht := tendsto_norm_atTop_iff_cobounded.mpr
    (modelMap_escape h.order h.width.1.1 i)
  obtain ⟨R,_,hr⟩ := atTop_basis_Ioi.cobounded_of_norm.eventually_iff.mp
    (ht.eventually (eventually_gt_atTop (‖P z‖+1)))
  have hb : ∀ᶠ x in 𝓝 z, x ∈ closure (pairSector Γ) → ‖P x‖ < ‖P z‖+1 :=
    eventually_nhdsWithin_iff.mp ((hp.continuous z hx).tendsto.norm.eventually
      (gt_mem_nhds (lt_add_one ‖P z‖)))
  have hc : IsCompact (A '' (closedBall 0 R ∩ D)) :=
    ((isCompact_closedBall (0:ℂ) R).inter_right isClosed_closure).image_of_continuousOn
      ((hp.continuous_half h hd i).mono inter_subset_right)
  apply image_mono (f := A) (show closedBall 0 R ∩ D ⊆ D from inter_subset_right)
  rw [← hc.isClosed.closure_eq]
  apply mem_closure_iff_nhds.mpr
  intro N hN
  obtain ⟨x,⟨h₁,h₂⟩,w,hw,rfl⟩ := mem_closure_iff_nhds.mp hz _ (inter_mem hN hb)
  refine ⟨_,h₁,w,⟨?_,hw⟩,rfl⟩
  obtain ⟨hu,he⟩ := hp.physical_closed h hd hw
  have hn := h₂ hu
  rw [he] at hn
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h₃ ↦ hn.not_ge (hr (show w ∈ norm ⁻¹' Ioi R from h₃)).le)

theorem Developed.image_iff (hp : Developed k 0 a Γ G P) (h : AdjacentPair ξ 0 Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) 0 a (pairSector Γ) B G)
    (hz : z ∈ pairSector Γ) :
    z ∈ ⋃ i : Bool, physical k Γ P i '' closure (modelHalf k (seamWidth Γ) i) ↔
    P z ∈ modelDomain k (seamWidth Γ) := by
  constructor
  · intro he
    obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp he
    have hne : w.im ≠ 0 := by
      intro hh
      exact hz.1 i ⟨w.re,by rw [physical,ite_eq_left hh]⟩
    exact mem_iUnion.mpr ⟨i,w,⟨hw,hne⟩,(hp.physical_closed h hd hw).2.symm⟩
  · intro he
    obtain ⟨i,w,hw,hw'⟩ := mem_iUnion.mp he
    exact mem_iUnion.mpr ⟨i,w,hw.1,hp.physical_eq h hd hw hz hw'.symm⟩

theorem Developed.onto_model (hp : Developed k 0 a Γ G P) (h : AdjacentPair ξ 0 Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) 0 a (pairSector Γ) B G)
    (hz : z ∈ pairSector Γ) : P z ∈ modelDomain k (seamWidth Γ) := by
  let D := ⋃ i : Bool, physical k Γ P i '' closure (modelHalf k (seamWidth Γ) i)
  have hc : IsClosed D := isClosed_iUnion_of_finite (hp.closed_image h hd)
  have ho : IsOpen (pairSector Γ ∩ D) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,hy'⟩
    have hh := (hp.unfolding.analytic _ hy).continuousAt.eventually
      ((image_open h.order h.width.1.1).mem_nhds ((hp.image_iff h hd hy).mp hy'))
    exact (show ∀ᶠ x in 𝓝 y, x ∈ pairSector Γ from h.open_sector.mem_nhds hy).and
      (by filter_upwards [hh,h.open_sector.mem_nhds hy] with x hx hx'
          exact (hp.image_iff h hd hx').mpr hx)
  have ha : a ∈ D := by
    apply (hp.image_iff h hd hd.tip).mpr
    rw [hp.unfolding.tip]
    exact mem_iUnion.mpr ⟨false,_,model_tip h.order h.width.1.1 false,
      modelMap_tip h.order h.width.1.1 false⟩
  have hs := h.connected_sector.subset_of_closure_inter_subset ho ⟨a,hd.tip,hd.tip,ha⟩
    (fun _ hx ↦ ⟨hx.2,closure_minimal inter_subset_right hc hx.1⟩)
  exact (hp.image_iff h hd hz).mp (hs hz).2

end HeunSpectralTrees.Selection
