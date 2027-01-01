module

public import HeunSpectralTrees.Finite.LowStokes

@[expose] public section

/-! # Boundary integrals along an exhaustion by smaller rectangles -/

namespace HeunSpectralTrees.Finite.Low

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate

noncomputable section

variable {F : ℂ → ℂ} {a b y : ℝ}

theorem flux_line (F : ℂ → ℂ) (y x : ℝ) :
    fluxForm F (x+y*I) = conj (shorePrimitive (lineAt F y) x)*lineAt F y x := by
  simp [fluxForm,sectorPrimitive,lineAt]

theorem SectorData.flux_small (d : SectorData F a b)
    {l : Filter ℝ} (h : EndsAtZero F a b l) : EndsAtZero (fluxForm F) a b l := by
  obtain ⟨M,hM,hm⟩ := d.majorant
  let C := |∫ t, M t|+1
  have hc : 0 < C := by unfold C; positivity
  intro ε hε
  filter_upwards [h (ε/C) (by positivity)] with x hx
  intro t ht
  rw [flux_line,norm_mul,norm_conj]
  have he : ‖shorePrimitive (lineAt F t) x‖ ≤ C :=
    (d.bounded_primitive hM hm ht x).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  exact (mul_le_mul he (hx t ht) (norm_nonneg _) hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')

theorem EndsAtZero.moving {l : Filter ℝ} (d : EndsAtZero F a b l)
    {u v t : ℕ → ℝ} (hu : ∀ n, u n ∈ Icc a b) (hv : ∀ n, v n ∈ Icc a b)
    (ht : Tendsto t atTop l) :
    Tendsto (fun n => ∫ y in u n..v n, F (t n+y*I)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hab := (hu 0).1.trans (hu 0).2
  have hd : 0 < b-a+1 := by linarith
  filter_upwards [ht.eventually (d (ε/(b-a+1)) (by positivity))] with n hn
  rw [Real.dist_eq,sub_zero,abs_norm]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun y (hy : y ∈ uIoc (u n) (v n)) => hn y
      ((uIcc_subset_Icc (hu n) (hv n)) (uIoc_subset_uIcc hy)))
  have hl : |v n-u n| < b-a+1 := by
    rw [abs_lt]
    constructor <;> linarith [(hu n).1,(hu n).2,(hv n).1,(hv n).2]
  apply hh.trans_lt
  rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
  exact mul_lt_mul_of_pos_left hl hε

theorem SectorData.flux_limit (d : SectorData F a b) {u : ℕ → ℝ}
    (hu : ∀ n, u n ∈ Icc a b) (hy : y ∈ Icc a b) (ht : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => ∫ x in -(n:ℝ)..(n:ℝ), fluxForm F (x+u n*I))
      atTop (𝓝 (shoreFlux (lineAt F y))) := by
  obtain ⟨M,hM,hm⟩ := d.majorant
  let H (s x : ℝ) := conj (shorePrimitive (lineAt F s) x)*lineAt F s x
  let U (n : ℕ) := Ioc (-(n:ℝ)) (n:ℝ)
  have h : Tendsto (fun n => ∫ x, (U n).indicator (H (u n)) x)
      atTop (𝓝 (∫ x, H y x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => (∫ x, M x)*M t) ?_ ?_ (hM.const_mul _) ?_
    · exact Eventually.of_forall fun n =>
        (flux_integrable (d.lines _ (hu n))).aestronglyMeasurable.indicator measurableSet_Ioc
    · apply Eventually.of_forall
      intro n
      filter_upwards [hm _ (hu n)] with x hx
      apply (norm_indicator_le_norm_self _ _).trans
      unfold H
      rw [norm_mul,norm_conj]
      have he := d.bounded_primitive hM hm (hu n) x
      exact mul_le_mul he hx (norm_nonneg _) ((norm_nonneg _).trans he)
    filter_upwards [d.trace] with x hx
    have hh : ContinuousWithinAt (fun t => H t x) (Icc a b) y :=
      (continuous_conj.continuousAt.comp_continuousWithinAt
        ((d.continuous_integral (Ioi x)).neg y hy)).mul (hx y hy)
    have htu := hh.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht,Eventually.of_forall hu⟩)
    apply htu.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop |x|)] with n hn
    exact (indicator_of_mem (show x ∈ U n from ⟨(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩) _).symm
  apply h.congr
  intro n
  rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
    integral_indicator (show MeasurableSet (U n) from measurableSet_Ioc)]
  simp only [flux_line,H,U]

end
end HeunSpectralTrees.Finite.Low
