module

public import HeunSpectralTrees.Periods.EndRegular

/-! # Differentiation of the regularized terminal action -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {w s t : ℂ} {Q : ℂ[X]}

def endAction (k : ℕ) (Q : ℂ[X]) (w s : ℂ) :=
  Complex.log w + ∫ x, endRegular k Q w s x ∂pathMeasure

/-- x decreases from one to zero along the terminal arc. -/
def endC (k : ℕ) (Q : ℂ[X]) (w s : ℂ) :=
  -(k:ℂ)⁻¹ * ∫ x, pathDensity s (endZ w) (endY k Q w s) x ∂pathMeasure

theorem end_derivative (hk : 0 < k) (hQ : Q.Monic) (hr : endRegion k Q t w)
    (hw : w ≠ 0) (hs : s ∈ ball t 1) :
    HasDerivAt (endAction k Q w) (-endC k Q w s) s := by
  have hg := endChange_continuous hk hr
  obtain ⟨L,hL⟩ := ((isCompact_closedBall t 1).prod isCompact_Icc).exists_bound_of_continuousOn hg
  have hb : closedBall t 1 ∈ 𝓝 s := mem_of_superset (isOpen_ball.mem_nhds hs) ball_subset_closedBall
  have hi (u : ℂ) (hu : u ∈ closedBall t 1) : Integrable (endRegular k Q w u) pathMeasure :=
    ((endRegular_continuous hk hr hu).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hc : ContinuousOn (endChange k Q w s) (Icc 0 1) :=
    hg.comp (f := fun x => (s,x)) (by fun_prop) fun _ h => ⟨ball_subset_closedBall hs,h⟩
  have he : Integrable (endChange k Q w s) pathMeasure :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have ht : Ioo (0:ℝ) 1 ∈ ae pathMeasure := ae_restrict_mem measurableSet_Ioo
  have hd : HasDerivAt (fun y => ∫ x, endRegular k Q w y x ∂pathMeasure)
      (∫ x, endChange k Q w s x ∂pathMeasure) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := endRegular k Q w) (F' := endChange k Q w) (bound := fun _ => L) hb ?_
      (hi _ (ball_subset_closedBall hs)) he.aestronglyMeasurable ?_ ?_ ?_).2
    · filter_upwards [hb] with u hu
      exact (hi _ hu).aestronglyMeasurable
    · filter_upwards [ht] with x hx
      exact fun u hu => hL (u,x) ⟨hu,Ioo_subset_Icc_self hx⟩
    · unfold pathMeasure
      exact ((continuousOn_const (c := L)).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    · filter_upwards [ht] with x hx
      exact fun u hu => endRegular_derivative hQ hr hw hu hx
  apply (hd.const_add (Complex.log w)).congr_deriv
  rw [endC,neg_mul,neg_neg,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  exact (end_eta k Q hw s hx.1).symm

theorem end_analytic (hk : 0 < k) (hQ : Q.Monic) (hr : endRegion k Q t w) (hw : w ≠ 0) :
    AnalyticAt ℂ (endAction k Q w) t ∧ AnalyticAt ℂ (endC k Q w) t := by
  have hd : ∀ᶠ s in 𝓝 t, HasDerivAt (endAction k Q w) (-endC k Q w s) s :=
    (show ∀ᶠ s in 𝓝 t, s ∈ ball t 1 from ball_mem_nhds t zero_lt_one).mono fun _ hs => end_derivative hk hQ hr hw hs
  have ha := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hd.mono fun _ h => h.differentiableAt)
  exact ⟨ha,ha.deriv.neg.congr (hd.mono fun s h => by simp [h.deriv])⟩

end HeunSpectralTrees.Periods
