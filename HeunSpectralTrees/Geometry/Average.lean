module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Analytic averages along families of contractions -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set MeasureTheory Metric Filter
open scoped Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {f : E → ℂ} {x : E} {L : ℝ → E →L[ℂ] E} {w : ℝ → ℂ}

set_option maxHeartbeats 500000 in
/-- Integrating a holomorphic function along contractions fixing the
center preserves a convergent joint expansion at that center. -/
theorem analytic_average (hf : AnalyticAt ℂ f x) (hL : Continuous L)
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, ‖L t‖ ≤ 1) (hx : ∀ t, L t x = x)
    (hw : Continuous w) (h₂ : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1) :
    AnalyticAt ℂ (fun z => ∫ t in (0:ℝ)..1, w t * f (L t z)) x := by
  obtain ⟨p,r,hp⟩ := hf
  let A := fun (n : ℕ) (t : ℝ) => w t • p.compContinuousLinearMap (L t) n
  have hA (n : ℕ) : Continuous (A n) := by
    have hcomp := (map_continuous (ContinuousMultilinearMap.compContinuousLinearMapLRight
      (E := fun _ : Fin n => E) (p n))).comp
        (continuous_pi fun _ => hL)
    exact hw.smul hcomp
  have hA' (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖A n t‖ ≤ ‖p n‖ := by
    unfold A
    rw [norm_smul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (h₂ t ht)).trans
    exact (p.norm_compContinuousLinearMap_le (L t) n).trans
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (h₁ t ht)))
  let q : FormalMultilinearSeries ℂ E ℂ := fun n => ∫ t in (0:ℝ)..1, A n t
  have hq (n : ℕ) : ‖q n‖ ≤ ‖p n‖ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := A n) (C := ‖p n‖) (by rw [uIoc_of_le zero_le_one]; exact fun t ht => hA' n t (Ioc_subset_Icc_self ht))
    simpa only [sub_zero,abs_one,mul_one,one_mul] using h
  refine ⟨q,r,hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le hq),hp.r_pos,?_⟩
  intro y hy
  let F := fun (n : ℕ) (t : ℝ) => A n t (fun _ => y)
  have he (n : ℕ) : q n (fun _ => y) = ∫ t in (0:ℝ)..1, F n t := by
    have hi : IntervalIntegrable (A n) volume 0 1 := (hA n).intervalIntegrable _ _
    unfold q F
    rw [intervalIntegral.integral_of_le zero_le_one,
      ContinuousMultilinearMap.integral_apply hi.1,intervalIntegral.integral_of_le zero_le_one]
  simp_rw [he]
  rw [mem_eball_zero_iff] at hy
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := F) (bound := fun n _ => ‖p n‖ * ‖y‖ ^ n)
  · intro n
    have hc : Continuous (F n) :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ (fun _ => y)).continuous.comp (hA n)
    exact hc.aestronglyMeasurable
  · intro n
    filter_upwards with t ht
    rw [uIoc_of_le zero_le_one] at ht
    apply ((A n t).le_opNorm (fun _ => y)).trans
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      mul_le_mul_of_nonneg_right (hA' n t (Ioc_subset_Icc_self ht)) (pow_nonneg (norm_nonneg y) n)
  · exact Eventually.of_forall fun _ _ => p.summable_norm_mul_pow (r := ‖y‖₊) (hy.trans_le hp.r_le)
  · exact intervalIntegrable_const
  · filter_upwards with t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hu := ((L t).le_opNorm y).trans
      (mul_le_of_le_one_left (norm_nonneg _) (h₁ _ (Ioc_subset_Icc_self ht)))
    have hl : L t y ∈ eball (0:E) r := by
      rw [mem_eball_zero_iff]
      exact lt_of_le_of_lt (by simpa using ENNReal.ofReal_le_ofReal hu) hy
    rw [map_add,hx]
    exact (hp.hasSum hl).mul_left (w t)

end HeunSpectralTrees.Geometry
