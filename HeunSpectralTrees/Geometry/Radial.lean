module

public import HeunSpectralTrees.Geometry.HeightCost
public import HeunSpectralTrees.Geometry.FiniteDistance
public import HeunSpectralTrees.Geometry.Crossing
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sharp local radial lower barriers -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter MeasureTheory Metric
open scoped Topology Interval

variable {k : ℕ} {Q : Polynomial ℂ} {t z x : ℂ} {p C R : ℝ}

def radial (C p r : ℝ) : ℝ := C * r ^ (p+1) / (p+1)

theorem radial_continuous (hp : -1 < p) (C : ℝ) : Continuous (radial C p) :=
  (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by linarith))).div_const _

theorem radial_deriv (hp : -1 < p) (C : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radial C p) (C * r ^ p) r := by
  have h := ((Real.hasDerivAt_rpow_const (p := p+1) (Or.inl hr.ne')).const_mul C).div_const (p+1)
  rw [add_sub_cancel_right,mul_left_comm, mul_div_cancel_left₀ _ (show p+1 ≠ 0 by linarith)] at h
  exact h

theorem radial_slope (hp : -1 < p) (hC : 0 < C) (hx : 0 < ‖x-z‖)
    {ρ : ℂ → ℝ} (hc : ContinuousAt ρ x) (hρ : C * ‖x-z‖ ^ p ≤ ρ x)
    (c : ℝ) (hc' : 1 < c) :
    ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ ∀ y ∈ ball x r,
      radial C p ‖y-z‖ - radial C p ‖x-z‖ ≤ M * ‖y-x‖ ∧ M ≤ c * ρ y := by
  have hd := radial_deriv hp C hx
  have hpos := mul_pos hC (Real.rpow_pos_of_pos hx p)
  have hs : ContinuousAt (dslope (radial C p) ‖x-z‖) ‖x-z‖ :=
    continuousAt_dslope_same.mpr hd.differentiableAt
  have hxc : ρ x < c * ρ x := by simpa using mul_lt_mul_of_pos_right hc' (hpos.trans_le hρ)
  obtain ⟨M,hm,hM⟩ := exists_between (hρ.trans_lt hxc)
  have hx' : ‖dslope (radial C p) ‖x-z‖ ‖x-z‖‖ < M := by
    rw [dslope_same,hd.deriv,Real.norm_eq_abs,abs_of_pos hpos]
    exact hm
  have hu : ContinuousAt (fun y => ‖y-z‖) x := (continuousAt_id.sub continuousAt_const).norm
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (((hs.norm.comp' (f := fun y => ‖y-z‖) hu).eventually (gt_mem_nhds hx')).and
      ((hc.const_mul c).eventually (lt_mem_nhds hM)))
  refine ⟨M,r,hpos.trans hm,hr,fun y hy => ⟨?_,(hball y hy).2.le⟩⟩
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs,← sub_smul_dslope (radial C p) ‖x-z‖ ‖y-z‖,norm_smul,mul_comm]
  refine mul_le_mul (hball y hy).1.le ?_ (norm_nonneg _) (hpos.trans hm).le
  rw [Real.norm_eq_abs]
  simpa using abs_norm_sub_norm_le (y-z) (x-z)

/-- Only the open segment away from the tip is needed for the slope
bound. At the last visit to the tip the lower barrier tends to zero. -/
theorem radial_cost (hp : -1 < p) (hC : 0 < C)
    (hreg : ∀ y : ℂ, 0 < ‖y-z‖ → ‖y-z‖ ≤ R →
      ContinuousAt (density k Q t) y ∧ C * ‖y-z‖ ^ p ≤ density k Q t y)
    {u : ℝ} (hu : u ∈ pathCosts k Q t z {x}) (hx : 0 < ‖x-z‖) (hR : ‖x-z‖ ≤ R) :
    radial C p ‖x-z‖ ≤ u := by
  obtain ⟨T,v,hT,hv,hfin,hf,he⟩ := hu
  let f := fun s => ‖position z v s - z‖
  have hc := position_continuousOn z hT hv
  have hfc : ContinuousOn f (Icc 0 T) := (hc.sub continuousOn_const).norm
  have h₀ : f 0 = 0 := by simp [f,position_zero]
  have h₁ : f T = ‖x-z‖ := by
    have h : position z v T = x := mem_singleton_iff.mp hfin
    simp [f,h]
  obtain ⟨a,b,ha,hab,hb,hfa,hfb,hmid⟩ := crossing_interval hT hfc h₀.le h₁.ge
  have hfa' : f a = 0 := le_antisymm hfa (norm_nonneg _)
  obtain ⟨d,hd,hd'⟩ := intermediate_value_Icc hab (hfc.mono (Icc_subset_Icc ha hb))
    ⟨hfa.trans hx.le,hfb⟩
  have had : a < d := hd.1.lt_of_ne (fun h => by
    rw [← h,hfa'] at hd'; exact hx.ne hd')
  have hdT := hd.2.trans hb
  change IntervalIntegrable (speed k Q t z v) volume 0 T at hf
  have hn : Icc 0 T ∈ 𝓝[>] a := Filter.mem_of_superset (Ioo_mem_nhdsGT had)
    (fun _ hy => ⟨ha.trans hy.1.le,hy.2.le.trans hdT⟩)
  have ht : Tendsto (fun s => radial C p (f d) - radial C p (f s)) (𝓝[>] a)
      (𝓝 (radial C p (f d) - radial C p (f a))) :=
    tendsto_const_nhds.sub (((radial_continuous hp C).continuousAt.tendsto).comp
      ((hfc a ⟨ha,hab.trans hb⟩).mono_left (nhdsWithin_le_of_mem hn)))
  rw [hd',hfa',show radial C p 0 = 0 by
    simp [radial,Real.zero_rpow (show p+1 ≠ 0 by linarith)],sub_zero] at ht
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT had] with s hs
  have h₀s := ha.trans hs.1.le
  have hreg' (r) (hr : r ∈ Icc s d) :
      ContinuousAt (density k Q t) (position z v r) ∧
      C * (f r) ^ p ≤ density k Q t (position z v r) := by
    rcases hr.2.eq_or_lt with heq|hlt
    · subst r
      exact hreg _ (hx.trans_eq hd'.symm) (hd'.trans_le hR)
    · have h := hmid r ⟨hs.1.trans_le hr.1,hlt.trans_le hd.2⟩
      exact hreg _ h.1 (h.2.le.trans hR)
  have hpos (r) (hr : r ∈ Icc s d) : 0 < f r := by
    rcases hr.2.eq_or_lt with heq|hlt
    · rw [heq,hd']; exact hx
    · exact (hmid r ⟨hs.1.trans_le hr.1,hlt.trans_le hd.2⟩).1
  have hbar := height_le_cost_of_slope (h := fun y => radial C p ‖y-z‖) hv hf
    h₀s hs.2.le hdT (fun _ _ => ((radial_continuous hp C).comp
      (continuous_id.sub continuous_const).norm).continuousAt)
    (fun r hr => radial_slope hp hC (hpos _ hr) (hreg' _ hr).1 (hreg' _ hr).2)
  rw [← hd']
  exact hbar.trans ((intervalIntegral.integral_mono_interval h₀s hs.2.le hdT
    (Eventually.of_forall fun u => mul_nonneg (density_nonneg k Q t (position z v u))
      (norm_nonneg (v u))) hf).trans_eq he.symm)

theorem radial_lower (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hp : -1 < p) (hC : 0 < C)
    (hreg : ∀ y : ℂ, 0 < ‖y-z‖ → ‖y-z‖ ≤ R →
      ContinuousAt (density k Q t) y ∧ C * ‖y-z‖ ^ p ≤ density k Q t y)
    (hx : 0 < ‖x-z‖) (hR : ‖x-z‖ ≤ R) :
    radial C p ‖x-z‖ ≤ distanceTo k Q t z {x} :=
  le_csInf (pathCosts_nonempty hk hd hm t z x) (fun _ hu => radial_cost hp hC hreg hu hx hR)

end HeunSpectralTrees.Geometry
