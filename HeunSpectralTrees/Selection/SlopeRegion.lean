module

public import HeunSpectralTrees.Selection.SlopeCone
public import HeunSpectralTrees.Selection.SlopeTransport

/-!
# Interior of the cone of an essential slope
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric

namespace HeunSpectralTrees.Selection

variable {F : ℂ → ℂ} {x a : ℂ} {U A : Set ℂ}

def essentialSlope (F : ℂ → ℂ) (x a : ℂ) : Prop :=
  ∀ r > 0, 0 < volume (ball x r ∩ {z | F z = a})

theorem constant_on_slope_cone (hF : Measurable F)
    (ho : IsOpen U) (hc : Convex ℝ U) (hx : x ∈ U)
    (ha : essentialSlope F x a)
    (hi : ∀ v ∈ slopeCone A a, v ≠ 0 → IncreasingIn (slopeIndicator F a) v U) :
    ∀ᵐ y ∂volume, y ∈ U → y - x ∈ interior (slopeCone A a) → F y = a := by
  have hu := locallyIntegrable_slopeIndicator hF a
  have hl := ae_order_of_increasing hu ho hc
  choose z hz hle using fun n : ℕ ↦ Measure.exists_mem_of_measure_ne_zero_of_ae
    (ha (1/((n:ℝ)+1)) (by positivity)).ne' (ae_restrict_of_ae hl)
  have ht : Tendsto z atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)] with n hn
    exact (mem_ball.mp (hz n).1).trans hn
  have he : ∀ᵐ y ∂volume, ∀ n, z n ∈ U → y ∈ U →
      IncreasingIn (slopeIndicator F a) (y-z n) U →
      slopeIndicator F a (z n) ≤ slopeIndicator F a y := by
    refine ae_all_iff.mpr fun n ↦ ?_
    by_cases hn : z n ∈ U
    · exact (hle n hn).mono fun _ hy _ ↦ hy
    · exact ae_of_all _ fun _ h ↦ (hn h).elim
  filter_upwards [he] with y hy hy' hcone
  have hlim : Tendsto (fun n ↦ y-z n) atTop (𝓝 (y-x)) :=
    tendsto_const_nhds.sub ht
  obtain ⟨n,hn,hv⟩ := ((ht.eventually (ho.mem_nhds hx)).and
    (hlim.eventually (mem_interior_iff_mem_nhds.mp hcone))).exists
  have hza : F (z n) = a := (hz n).2
  by_cases heq : y-z n = 0
  · exact (congrArg F (sub_eq_zero.mp heq)).trans hza
  have h := hy n hn hy' (hi _ hv heq)
  by_contra hbad
  simp [slopeIndicator,hza,hbad] at h
  exact one_pos.not_ge h

end HeunSpectralTrees.Selection
