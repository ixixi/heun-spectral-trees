module

public import HeunSpectralTrees.LowContact.ContourEnd
public import HeunSpectralTrees.Finite.HighChartEnds

@[expose] public section

/-! # The two end estimates for the reciprocal differential -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology

open HeunSpectralTrees.Finite.High HeunSpectralTrees.Finite.High.Strip

variable {T : ℂ} {k : ℕ} {A : ℂ → ℂ}

theorem faces_slit (h : T.im ≠ 0) : faces T ⊆ Complex.slitPlane := by
  rw [faces_eq h]
  intro z hz
  by_cases e : z.im=0
  · have hh : 0 < tilt T z := hz.2
    left
    simpa [tilt,pos,ht,e] using hh
  exact Or.inr e

theorem apex_contour (hk : 0 < k) (h : T.im ≠ 0) (ha : Models k (faces T) A) :
    Tendsto (fun w => w*(1/A w)) (𝓝[faces T] 0) (𝓝 0) := by
  obtain ⟨G,hs,hg⟩ := ha.apex
  have he : 0 < (1 - apexPower k).re := by
    rw [Complex.sub_re,Complex.one_re,apexPower,Complex.ofReal_re,sub_pos,P,
      div_lt_iff₀ (by positivity),one_mul,lt_div_iff₀ (by positivity)]
    linarith
  have hn : 1-apexPower k ≠ 0 := fun e => he.ne' (by rw [e,Complex.zero_re])
  have hc := (Complex.continuousAt_cpow_const_of_re_pos (z := 0) (Or.inl le_rfl) he).tendsto
  rw [Complex.zero_cpow hn] at hc
  have hm := power_limit hk (faces_slit h)
  have hq := (hc.mono_left nhdsWithin_le_nhds).div (hs.slope.comp hm) hs.2.2
  rw [zero_div] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hg] with w hw hw'
  change w^(1-apexPower k) / (G (w ^ apexPower k)/w^apexPower k) = _
  have hw₀ : w ≠ 0 := hw.2
  have hp : w^apexPower k ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hw₀)
  rw [hw',Complex.cpow_sub _ _ hw₀,Complex.cpow_one,div_div_div_cancel_right₀ hp,mul_one_div]

theorem cylinder_contour (h : Models k (faces T) A) :
    Tendsto (fun w => 1/A w) (distant T) (𝓝 0) := by
  obtain ⟨G,hs,hg⟩ := h.cylinder
  have hr := hs.1.continuousAt.continuousWithinAt.tendsto.comp (exp_limit (faces T))
  rw [hs.2.1] at hr
  refine hr.congr' ?_
  filter_upwards [hg] with w hw
  rw [hw,one_div,inv_inv];rfl

end HeunSpectralTrees.LowContact.Hull
