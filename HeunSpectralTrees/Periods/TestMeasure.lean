module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Local identification of finite measures by compactly supported tests -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory Filter Set
open scoped Topology

variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {U V : Set ℂ}

def testCut (g : ℂ → ℝ) (n : ℕ) (z : ℂ) := 1-(1-g z)^n

theorem limit_testCut (μ : Measure ℂ) [IsFiniteMeasure μ] {g : ℂ → ℝ}
    (hU : IsOpen U) (hs : Function.support g = U)
    (hc : Continuous g) (hr : range g ⊆ Icc 0 1) :
    Tendsto (fun n => ∫ z, testCut g n z ∂μ) atTop (𝓝 (μ.real U)) := by
  rw [← integral_indicator_one hU.measurableSet]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) _
    (integrable_const _) _ _
  · intro n
    exact (show Continuous (testCut g n) from by unfold testCut; fun_prop).aestronglyMeasurable
  · intro n
    filter_upwards with x
    have hv := hr (mem_range_self x)
    rw [testCut,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀
      (sub_nonneg.mpr hv.2) (sub_le_self _ hv.1)))]
    exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr hv.2) _)
  · filter_upwards with x
    by_cases hx : x ∈ U
    · have hx' : g x ≠ 0 := by rwa [← hs] at hx
      have hv := hr (mem_range_self x)
      have hp : 1-g x < 1 := sub_lt_self _ (hv.1.lt_of_ne hx'.symm)
      rw [indicator_of_mem hx]
      simpa [testCut] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (sub_nonneg.mpr hv.2) hp).const_sub 1
    · have hx' : g x = 0 := by
        by_contra h
        exact hx (hs ▸ (show x ∈ Function.support g from h))
      simp [testCut,hx',indicator_of_notMem hx]

theorem measure_eq_of_tests (ho : IsOpen V)
    (hk : IsCompact (closure V)) (hs : closure V ⊆ U)
    (he : ∀ p : ℂ → ℝ, HasCompactSupport p → ContDiff ℝ 1 p → tsupport p ⊆ U →
      (∫ z, p z ∂μ) = ∫ z, p z ∂ν) :
    μ.restrict V = ν.restrict V := by
  apply Measure.ext_of_generateFrom_of_iUnion {s : Set ℂ | IsOpen s} (fun _ : ℕ => (Set.univ : Set ℂ))
    BorelSpace.measurable_eq isPiSystem_isOpen (by rw [iUnion_const]) (fun _ => (isOpen_univ : IsOpen (Set.univ : Set ℂ)))
    (fun _ => measure_ne_top _ _)
  intro S hS
  change IsOpen S at hS
  have h := hS.inter ho
  rw [Measure.restrict_apply hS.measurableSet,Measure.restrict_apply hS.measurableSet]
  obtain ⟨g,hg,hc,hr⟩ := h.exists_contDiff_support_eq (n := 1)
  have hlim := limit_testCut μ h hg hc.continuous hr
  have hh : μ.real (S ∩ V) = ν.real (S ∩ V) := by
    refine tendsto_nhds_unique (hlim.congr (f₂ := fun n => ∫ z, testCut g n z ∂ν) ?_)
      (limit_testCut ν h hg hc.continuous hr)
    intro n
    have hb : tsupport (testCut g n) ⊆ closure V := by
      apply closure_mono
      intro z hz
      have hgz : g z ≠ 0 := by intro e; exact hz (by simp [testCut,e])
      exact (show z ∈ S ∩ V from hg ▸ (show z ∈ Function.support g from hgz)).2
    exact he _ (hk.of_isClosed_subset (isClosed_tsupport _) hb)
      (by unfold testCut; fun_prop) (hb.trans hs)
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp hh

end HeunSpectralTrees.Periods
