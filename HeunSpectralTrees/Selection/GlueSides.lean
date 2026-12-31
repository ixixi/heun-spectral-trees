module

public import HeunSpectralTrees.Selection.GlueSideEnd

/-!
# Propagation of the end orientation along each seam
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t : ℂ} {s : ℝ} {i : Bool}
    {Γ : Bool → ℝ → ℂ} {F : ℂ → ℂ}

theorem AdjacentPair.correct_side (h : AdjacentPair ξ t Γ) (i : Bool) (hs : 0 < s) :
    HasSide (pairSector Γ) (Γ i) s i := by
  obtain ⟨P,U,hC⟩ := cylinder_chart h.pos (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) h.mult t
  obtain ⟨R,hR,hm,hf,he⟩ := h.outer_band hC
  let S := {u | HasSide (pairSector Γ) (Γ i) u i}
  have hcont := (h.ray i).2.1
  have hsub : Ioi (0:ℝ) ⊆ interior S := by
    apply isPreconnected_Ioi.subset_of_closure_inter_subset isOpen_interior
    · obtain ⟨r,hr⟩ := exists_gt R
      obtain ⟨j,hj⟩ := h.has_side i (hR.trans hr)
      have heq : j = i := hj.from_band h.width.1.1 hr hm
        ((show ∀ᶠ u in 𝓝 r, R < u from lt_mem_nhds hr).mono fun u hu ↦ (he i u hu).1)
        (hf _ (by rw [(onLine_parts _ _).1]; exact hr)).1
      subst j
      exact ⟨r,hR.trans hr,mem_interior_iff_mem_nhds.mpr (hj.near hcont)⟩
    · rintro u ⟨hu,hu'⟩
      obtain ⟨j,hj⟩ := h.has_side i hu'
      obtain ⟨w,⟨hw,hw'⟩,hw''⟩ := mem_closure_iff_nhds.mp hu _
        ((hj.near hcont).and (show ∀ᶠ w in 𝓝 u, 0 < w from lt_mem_nhds hu'))
      have heq : j = i := hw.unique (show w ∈ S from interior_subset hw'') hcont
        (h.edge i _ hw').1
      subst j
      exact mem_interior_iff_mem_nhds.mpr (hj.near hcont)
  exact show s ∈ S from interior_subset (hsub hs)

theorem AdjacentPair.chart_side (h : AdjacentPair ξ t Γ) (hs : 0 < s)
    (hf : lineChart (Γ i) s F) :
    ∀ᶠ z in 𝓝 (Γ i s), z ∈ pairSector Γ ↔ F z ∈ sideHalf i := by
  let x := Γ i s
  let G := hf.1.hasStrictDerivAt.localInverse F _ x hf.2.1
  have hg : AnalyticAt ℂ G (F x) := hf.1.analyticAt_localInverse hf.2.1
  have hl : ∀ᶠ y in 𝓝 x, G (F y) = y := hf.1.hasStrictDerivAt.eventually_left_inverse hf.2.1
  have hr : ∀ᶠ y in 𝓝 (F x), F (G y) = y := hf.1.hasStrictDerivAt.eventually_right_inverse hf.2.1
  have ht := hg.continuousAt.tendsto
  rw [hl.self_of_nhds] at ht
  obtain ⟨r,hr₀,he⟩ := Metric.eventually_nhds_iff_ball.mp
    (hr.and (hg.eventually_analyticAt.and (ht.eventually (h.straight hs hf))))
  have hb : ∀ᶠ y in 𝓝 x, F y ∈ ball (F x) r := hf.1.continuousAt.eventually
    (isOpen_ball.mem_nhds (mem_ball_self hr₀))
  let V := ball (F x) r ∩ sideHalf i
  have hc : IsPreconnected (G '' V) :=
    ((convex_ball (F x) r).inter (sideHalf_convex i)).isPreconnected.image G
      (fun y hy ↦ (he _ hy.1).2.1.continuousAt.continuousWithinAt)
  have hsub : G '' V ⊆ rayComplement Γ := by
    rintro z ⟨w,hw,rfl⟩
    obtain ⟨hw₀,_,hw'⟩ := he _ hw.1
    apply hw'.mp
    rw [hw₀]
    cases i
    · exact ne_of_gt hw.2
    · exact ne_of_lt hw.2
  have hside := eventually_nhdsWithin_iff.mp
    ((h.correct_side i hs).all_charts (h.ray i).2.1 hf)
  obtain ⟨z,⟨hz,hz',hz''⟩,hZ⟩ := mem_closure_iff_nhds.mp (h.edge i s hs).1 _
    (hside.and (hl.and hb))
  have hinc := hc.subset_connectedComponentIn
    (show z ∈ G '' V from ⟨_,⟨hz'',hz hZ⟩,hz'⟩) hsub
  rw [h.component hZ] at hinc
  filter_upwards [hside,hl,hb] with w hw hw' hw''
  exact ⟨hw,fun h ↦ hinc ⟨_,⟨hw'',h⟩,hw'⟩⟩

end HeunSpectralTrees.Selection
