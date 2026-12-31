module

public import HeunSpectralTrees.Main.FluxLocal
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith

/-! # Cumulative mass along an embedded half-arc -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Set Filter MeasureTheory Metric
open scoped Topology
variable {z : ℝ → ℂ} {r a b : ℝ} {μ : Measure ℂ} [IsFiniteMeasure μ] [NullSingletonClass μ]

def cumulative (μ : Measure ℂ) (z : ℝ → ℂ) (x : ℝ) : ℝ := μ.real (z '' Icc 0 x)

theorem cumulative_add (hc : ContinuousOn z (Ico 0 r)) (hi : InjOn z (Ico 0 r))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < r) :
    cumulative μ z b = cumulative μ z a + μ.real (z '' Icc a b) := by
  have he : μ.real (z '' Icc 0 a ∩ z '' Icc a b) = 0 := by
    refine measureReal_mono_null (s₂ := {z a}) ?_ (by simp [Measure.real])
    rintro w ⟨⟨x,hx,rfl⟩,y,hy,hxy⟩
    have h := hi (show y ∈ Ico 0 r from ⟨ha.trans hy.1,hy.2.trans_lt hb⟩)
      (show x ∈ Ico 0 r from ⟨hx.1,(hx.2.trans hab).trans_lt hb⟩) hxy
    rw [le_antisymm hx.2 (h ▸ hy.1)]
    exact mem_singleton _
  have hm := (isCompact_Icc.image_of_continuousOn
    (hc.mono (show Icc a b ⊆ Ico 0 r from fun _ ht ↦ ⟨ha.trans ht.1,ht.2.trans_lt hb⟩))).measurableSet
  unfold cumulative
  rw [← measureReal_union_add_inter hm,he,add_zero,← image_union,Icc_union_Icc_eq_Icc ha hab]

theorem cumulative_zero (hc : ContinuousOn z (Ico 0 r)) (hr : 0 < r) :
    Tendsto (cumulative μ z) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨U,hu,ho,hm⟩ := Set.exists_isOpen_lt_of_lt {z 0} (ENNReal.ofReal ε)
    (show μ {z 0} < ENNReal.ofReal ε by simp [hε])
  have h₀ := hc (0:ℝ) ⟨le_rfl,hr⟩
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (h₀ (ho.mem_nhds (hu (mem_singleton (z 0)))))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hs hr)] with x hx
  have hh : z '' Icc 0 x ⊆ U := by
    rintro _ ⟨u,hu,rfl⟩
    apply hsub
    exact ⟨by simpa [mem_ball,Real.dist_eq,abs_of_nonneg hu.1] using
      (hu.2.trans_lt (lt_min_iff.mp hx.2).1),hu.1,hu.2.trans_lt (lt_min_iff.mp hx.2).2⟩
  rw [Real.dist_eq,sub_zero,cumulative,abs_of_nonneg measureReal_nonneg]
  rw [Measure.real,← ENNReal.toReal_ofReal hε.le]
  exact ENNReal.toReal_lt_toReal (by finiteness) (by finiteness) |>.mpr
    ((measure_mono hh).trans_lt hm)

end HeunSpectralTrees.Planar
