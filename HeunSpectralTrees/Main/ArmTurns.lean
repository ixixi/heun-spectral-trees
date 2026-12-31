module

public import HeunSpectralTrees.Main.ArmOrder

/-! # Identifying the edge contributions with the turns in the vertex charts -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter MeasureTheory Polynomial
open scoped Topology Function
variable {k : ℕ} {Q : ℂ[X]} {μ : Measure ℂ} {V : Set ℂ}
  {G : ∀ v : V, Chart k Q μ v.val} {f : Flag k Q μ V} {b : Branches G}

variable [IsProbabilityMeasure μ] [NullSingletonClass μ]

omit [NullSingletonClass μ] in
theorem Chart.cumulative_pos {v : ℂ} (g : Chart k Q μ v)
    (ht : μ.support = spectralTree k Q)
    (i : Fin g.d) {x : ℝ} (hx : x ∈ Ioo 0 g.R) :
    0 < cumulative μ (g.z i) x := by
  have h := g.window i 0 x le_rfl hx.1 hx.2.le
  rw [← ht] at h
  exact (relative_mass_pos ((nonempty_Ioo.mpr hx.1).image (g.z i)) h).trans_le
    (measureReal_mono (image_mono Ioo_subset_Icc_self))

theorem Flag.weight_pos (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (f : Flag k Q μ V) : 0 < f.weight := by
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr (zero_lt_one : (0:ℝ) < 1)
  have h := ((f.gap hk hd hQ hm hx).bounds hk hd hQ hm).1
  exact h.trans_le (sub_le_self _ measureReal_nonneg)

theorem Tracks.weight (h : Tracks G f b)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : μ.support = spectralTree k Q) :
    f.weight = (G b.1).turn b.2 := by
  obtain ⟨u,hu,he⟩ := h.parameter
  let g := G b.1
  have hx := (tendsto_const_nhds (x := g.turn b.2)).sub
    ((cumulative_zero (μ := μ) (g.star.continuous b.2) g.star.radius_pos).comp hu)
  have hy := (tendsto_const_nhds (x := f.weight)).sub
    (cumulative_zero (μ := μ) (r := 1) (f.path.cont.mono Ico_subset_Icc_self) zero_lt_one)
  rw [sub_zero] at hx hy
  symm
  apply limit_of_ordered_gaps hx hy
  filter_upwards [he,Ioo_mem_nhdsGT zero_lt_one] with x hxx hxy
  have hh := g.gap b.2 (u x) ⟨hxx.1.1,hxx.1.2.trans g.cut.2⟩
  have ht' : g.z b.2 (u x) = f.path.z x := hxx.2
  rw [ht'] at hh
  exact ⟨sub_lt_self _ (g.cumulative_pos ht _ hxx.1),sub_le_self _ measureReal_nonneg,
    hh.compare (f.gap hk hd hQ hm hxy) hk hd hQ hm⟩

end HeunSpectralTrees.Planar
