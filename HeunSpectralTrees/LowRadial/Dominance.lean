module

public import HeunSpectralTrees.LowRadial.LocalDensity
public import HeunSpectralTrees.LowRadial.Ends

@[expose] public section

/-! # A common integrable bound for all rays of a closed sector -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {A C x y : ℝ}

def inside (Q : Fin (k+1) → ℂ) (C x : ℝ) :=
  Real.exp (x/k) * (C * ∑ j, localTerm k (Q j).re x)

theorem inside_integrable (hk : 1 < k) (hA : ∀ j, |(Q j).re| ≤ A) (C : ℝ) :
    IntegrableOn (inside Q C) (Icc (-(A+1)) (A+1)) := by
  have hs : IntegrableOn (fun x => ∑ j, localTerm k (Q j).re x) (Icc (-(A+1)) (A+1)) := by
    refine integrable_finsetSum _ fun j _ => integrable_localTerm hk ?_ ?_
    · linarith [(abs_le.mp (hA j)).1]
    · linarith [(abs_le.mp (hA j)).2]
  have hc : Continuous (fun x : ℝ => Real.exp (x/k)) := by fun_prop
  exact IntegrableOn.continuousOn_mul hc.continuousOn (hs.const_mul C) isCompact_Icc

theorem inside_bound (Q : Fin (k+1) → ℂ) (m i : Fin (k+1)) (hC : 0 ≤ C)
    (he : x ≠ (Q i).re)
    (h : ‖∏ j ∈ Finset.univ.erase i, factor Q m j ((x:ℂ)+(y:ℂ)*I)‖ ≤ C) :
    ‖eta Q m ((x:ℂ)+(y:ℂ)*I)‖ ≤ inside Q C x := by
  have hs : localTerm k (Q i).re x ≤ ∑ j, localTerm k (Q j).re x := by
    apply Finset.single_le_sum (f := fun j => localTerm k (Q j).re x) _ (Finset.mem_univ i)
    intros
    unfold localTerm
    positivity
  have ht : ‖∏ j, factor Q m j ((x:ℂ)+(y:ℂ)*I)‖ ≤ C * ∑ j, localTerm k (Q j).re x := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),norm_mul]
    exact mul_le_mul h ((localTerm_bound Q m i y he).trans hs) (norm_nonneg _) hC
  rw [norm_prod] at ht
  simp_rw [factor_norm] at ht
  rw [eta_norm,inside]
  exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le

theorem eta_bound (hk : 1 < k) (hQ : Good Q) (m : Fin (k+1)) :
    ∃ M : ℝ → ℝ, Integrable M ∧ ∀ y ∈ sector Q m, ∀ᵐ x : ℝ,
      ‖eta Q m ((x:ℂ)+(y:ℂ)*I)‖ ≤ M x := by
  obtain ⟨A,hA0,hA⟩ := width Q
  obtain ⟨C,hC,hcomp⟩ := local_product hQ m (A+1)
  have hp0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hl := (integrableOn_exp_mul_Iic (inv_pos.mpr hp0) (-(A+1))).mul_const (leftConst k)
  have hr := (integrableOn_exp_neg_Ioi (A+1)).const_mul (topConst k A)
  have hc := (inside_integrable hk hA C).mono_set Ioc_subset_Icc_self
  refine ⟨_,(((integrable_indicator_iff measurableSet_Iic).mpr hl).add
    ((integrable_indicator_iff measurableSet_Ioc).mpr hc)).add
    ((integrable_indicator_iff measurableSet_Ioi).mpr hr),?_⟩
  intro y hy
  have hs : ∀ᵐ x : ℝ, ∀ j, x ≠ (Q j).re := ae_all_iff.mpr fun _ => ae_iff.mpr (by simp)
  filter_upwards [hs] with x hx
  by_cases hl' : x ≤ -(A+1)
  · have he : ¬ A+1 < x := by linarith
    have hp : x+A ≤ -1 := by linarith
    simpa [indicator,hp,not_lt.mpr hp,he] using eta_left hA m y hl'
  have hp : -1 < x+A := by linarith
  by_cases hr' : x ≤ A+1
  · obtain ⟨i,hi⟩ := hcomp x ⟨(lt_of_not_ge hl').le,hr'⟩ y hy
    simpa [indicator,hp,not_le.mpr hp,hr',not_lt.mpr hr'] using inside_bound Q m i hC (hx i) hi
  · simpa [indicator,hp,not_le.mpr hp,hr',lt_of_not_ge hr'] using eta_right hk hA m y (lt_of_not_ge hr').le

theorem eta_integrable (hk : 1 < k) (hQ : Good Q) (m : Fin (k+1)) (y : ℝ) (hy : y ∈ sector Q m) :
    Integrable (fun x : ℝ => eta Q m ((x:ℂ)+(y:ℂ)*I)) := by
  obtain ⟨M,hM,hm⟩ := eta_bound hk hQ m
  exact hM.mono' ((eta_measurable Q m).comp
    (show Measurable (fun x : ℝ => (x:ℂ)+(y:ℂ)*I) by fun_prop)).aestronglyMeasurable (hm y hy)

end
end HeunSpectralTrees.LowRadial
