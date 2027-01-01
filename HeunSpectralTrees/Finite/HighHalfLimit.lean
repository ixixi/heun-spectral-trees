module

public import HeunSpectralTrees.Finite.HighModelComposition

@[expose] public section

/-! # Uniform limits on a strip by gluing the two open halves -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Filter Set Topology
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {l : Filter ℝ} {f g h : ℂ → ℂ} {c : ℂ}

theorem on_axis (hk : 0 < k) {z : ℂ} (hz : z.im = π/k)
    (hc : ContinuousAt f z) {δ : ℝ}
    (hh : ∀ w : ℂ, w.re = z.re → w ∈ slit k → dist (f w) c < δ) :
    dist (f z) c ≤ δ := by
  have hy : 0 < z.im := by rw [hz]; positivity
  have hl : Tendsto (fun y : ℝ => (z.re:ℂ) + y*I) (𝓝[<] z.im) (𝓝 z) := by
    have hd : Continuous (fun y : ℝ => (z.re:ℂ) + y*I) := by fun_prop
    simpa using! (hd.tendsto z.im).mono_left (nhdsWithin_le_nhds (s := Iio z.im))
  apply le_of_tendsto ((hc.tendsto.comp hl).dist tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds hy)] with y hy' hy₀
  exact (hh _ (by simp) (by simpa [slit,← hz] using (show y ∈ Ioo 0 z.im from
    ⟨hy₀,hy'⟩))).le

theorem full_limit (hk : 0 < k) (hc : ∀ z ∈ both k, ContinuousAt f z)
    (ha : ∀ z ∈ slit k, f z = g z)
    (hb : ∀ z ∈ both k, π/k < z.im → f z = h (mirror k z))
    (hl : Tendsto g (endOf (slit k) l) (𝓝 c))
    (hr : Tendsto h (endOf (slit k) l) (𝓝 c)) :
    Tendsto f (endOf (both k) l) (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε he => along_iff.mpr ?_
  filter_upwards [along_iff.mp (Metric.tendsto_nhds.mp hl _ (half_pos he)),
    along_iff.mp (Metric.tendsto_nhds.mp hr _ he)] with x hx hy z hz hs
  have hh : ∀ w : ℂ, w.re = z.re → w ∈ slit k → dist (f w) c < ε/2 := by
    intro w hw hw'
    rw [ha _ hw']
    exact hx _ (hw.trans hz) hw'
  rcases lt_trichotomy z.im (π/k) with hu|hu|hu
  · exact (hh _ rfl ⟨hs.1,hu⟩).trans (half_lt_self he)
  · exact (on_axis hk hu (hc z hs) hh).trans_lt (half_lt_self he)
  rw [hb _ hs hu]
  exact hy _ (by simpa [mirror,tipPoint,two_mul] using hz) (mirror_upper hs hu)

end
end HeunSpectralTrees.Finite.High.Strip
