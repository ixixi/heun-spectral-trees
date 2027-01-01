module

public import HeunSpectralTrees.Finite.LowSector

@[expose] public section

/-! # A primitive on an open strip from its horizontal tails -/

namespace HeunSpectralTrees.Finite.Low

open MeasureTheory Set Filter Topology Complex Metric

noncomputable section

def sectorPrimitive (F : ℂ → ℂ) (z : ℂ) :=
  shorePrimitive (lineAt F z.im) z.re

variable {F : ℂ → ℂ} {a b u v : ℝ}

theorem between_interior (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) :
    uIcc u v ⊆ Ioo a b :=
  fun _ ht => ⟨(lt_min hu.1 hv.1).trans_le ht.1,ht.2.trans_lt (max_lt hu.2 hv.2)⟩

theorem SectorData.vertical (d : SectorData F a b) (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b)
    (x : ℝ) :
    shorePrimitive (lineAt F v) x - shorePrimitive (lineAt F u) x =
      I * ∫ y in u..v, F (x+y*I) := by
  have h (R : ℝ) : (∫ t in x..R, lineAt F u t) - (∫ t in x..R, lineAt F v t) +
      I*(∫ y in u..v, F (R+y*I)) - I*(∫ y in u..v, F (x+y*I)) = 0 := by
    exact integral_boundary_rect_eq_zero_of_differentiableOn F (⟨x,u⟩:ℂ) (⟨R,v⟩:ℂ)
      (fun z hz => (d.interior z (between_interior hu hv hz.2)).1.differentiableWithinAt)
  have hu' := Ioo_subset_Icc_self hu
  have hv' := Ioo_subset_Icc_self hv
  have h₁ := intervalIntegral_tendsto_integral_Ioi x (d.lines u hu').integrableOn tendsto_id
  have h₂ := intervalIntegral_tendsto_integral_Ioi x (d.lines v hv').integrableOn tendsto_id
  have h₃ := (d.pos.vertical hu' hv').const_mul I
  have h₄ := tendsto_nhds_unique (((h₁.sub h₂).add h₃).sub_const
    (I*∫ y in u..v, F (x+y*I))) ((tendsto_const_nhds (x := (0:ℂ))).congr'
      (Eventually.of_forall fun R => (h R).symm))
  unfold shorePrimitive
  rw [mul_zero,add_zero,sub_eq_zero] at h₄
  rw [← h₄]
  ring

theorem SectorData.primitive_sub (d : SectorData F a b) {z w : ℂ} (hz : z.im ∈ Ioo a b)
    (hw : w.im ∈ Ioo a b) :
    sectorPrimitive F w - sectorPrimitive F z = wedgeIntegral z w F := by
  have h₁ := d.vertical hz hw w.re
  have hi := d.lines _ (Ioo_subset_Icc_self hz)
  have h₂ := intervalIntegral.integral_Ioi_sub_Ioi' (hi.integrableOn (s := Ioi z.re))
    (hi.integrableOn (s := Ioi w.re))
  unfold sectorPrimitive
  rw [wedgeIntegral,smul_eq_mul,← h₁]
  change _ = (∫ t in z.re..w.re, lineAt F z.im t) + _
  rw [← h₂]
  unfold shorePrimitive
  ring

theorem SectorData.primitive_deriv (d : SectorData F a b) {z : ℂ} (hz : z.im ∈ Ioo a b) :
    HasDerivAt (sectorPrimitive F) (F z) z := by
  have hu : {w : ℂ | w.im ∈ Ioo a b} ∈ 𝓝 z := continuous_im.continuousAt (Ioo_mem_nhds hz.1 hz.2)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hu
  have hd : DifferentiableOn ℂ F (ball z r) := fun w hw =>
    (d.interior w (hs hw)).1.differentiableWithinAt
  have h := hd.isConservativeOn.hasDerivAt_wedgeIntegral hd.continuousOn (mem_ball_self hr)
  apply (h.add_const (sectorPrimitive F z)).congr_of_eventuallyEq
  filter_upwards [hu] with w hw
  exact (sub_eq_iff_eq_add.mp (d.primitive_sub hz hw))

end
end HeunSpectralTrees.Finite.Low
