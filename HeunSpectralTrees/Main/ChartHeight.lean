module

public import HeunSpectralTrees.Main.OutgoingPhase
public import HeunSpectralTrees.Main.BallPrimitive
public import HeunSpectralTrees.Main.RadialHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Matching the normalized chart to the radial integral -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator
open Filter Topology Bornology Geometry Set MeasureTheory Metric
variable {k : ℕ} (A : Operator k) {γ : ℝ → ℂ} {t z : ℂ} {P : ℂ → ℂ}

def extendedPrimitive (t : ℂ) : ℂ → ℂ := rayIntegral (dslope (A.outgoing t) 0)

theorem extendedPrimitive_eq (hp : A.IsOutgoingPrimitive t P)
    (ha : ∀ w ∈ ball (-1:ℂ) 2, AnalyticAt ℂ (A.outgoing t) w)
    {w : ℂ} (hw : w ∈ ball (-1:ℂ) 2) : A.extendedPrimitive t w = P w := by
  have h₀ : ball (-1:ℂ) 2 ∈ 𝓝 0 := isOpen_ball.mem_nhds (in_outer_ball (by norm_num) zero_ne_one)
  have hd : DifferentiableOn ℂ (dslope (A.outgoing t) 0) (ball (-1:ℂ) 2) :=
    (Complex.differentiableOn_dslope h₀).mpr fun y hy =>
      (ha y hy).differentiableAt.differentiableWithinAt
  exact rayIntegral_eq hp.1 hp.2 hd.continuousOn hw

theorem extendedPrimitive_at_one (hc : ∀ w : ℂ, ‖w‖ ≤ 1 →
    ContinuousAt (dslope (A.outgoing t) 0) w) :
    Real.log ‖t‖ - (A.extendedPrimitive t 1).re = A.radialHeight t := by
  let F := fun x : ℝ => dslope (A.outgoing t) 0 x
  have hh : ContinuousOn F (Icc 0 1) := by
    intro x hx
    have h : ‖(x:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2
    exact ((hc x h).comp' (f:=Complex.ofReal) (x:=x)
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hi : IntegrableOn F (Icc 0 1) volume := hh.integrableOn_compact isCompact_Icc
  have hi' : Integrable F (volume.restrict (Ioc 0 1)) := hi.mono_set Ioc_subset_Icc_self
  have he : (∫ x in Ioc (0:ℝ) 1, (F x).re) = (∫ x in Ioc (0:ℝ) 1, F x).re := integral_re hi'
  simp only [extendedPrimitive,rayIntegral,mul_one,radialHeight,intervalIntegral.integral_of_le
    (zero_le_one : (0:ℝ) ≤ 1)]
  rw [← he]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  dsimp only [F]
  rw [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hx.1.ne'),slope_def_field,sub_zero,
    outgoing_zero,Complex.div_ofReal_re,Complex.sub_re,Complex.one_re,outgoing,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_one,
    ← Complex.ofReal_sub,← Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
  simp [Complex.mul_re]

theorem chart_derivative (ht : t ≠ 0) (hz : z ≠ 0)
    (hp : A.IsOutgoingPrimitive t P) (hw : t/z ∈ ball (-1:ℂ) 2) :
    HasDerivAt (fun x : ℂ => Complex.log (x/z) - P (t/x)) (A.outgoing t (t/z)/z) z := by
  have hl := ((hasDerivAt_id' z).div_const z).clog
    (by simp [hz,Complex.one_mem_slitPlane])
  have hh : HasDerivAt (fun x : ℂ => t/x) (-(t/z^2)) z := by
    convert (hasDerivAt_const z t).div (hasDerivAt_id' z) hz using 1
    ring
  have h := hl.sub ((hp.2 _ hw).comp z hh)
  rw [div_self hz,div_one,dslope_of_ne _ (div_ne_zero ht hz),slope_def_field,sub_zero,
    outgoing_zero] at h
  convert! h using 1
  field_simp
  ring

theorem height_along_ray (hm : ∀ z, (A.Q k).rootMultiplicity z < k)
    (ht : t ≠ 0) (hγ : IsShortestRay k (A.Q k) t γ) (hp : A.IsOutgoingPrimitive t P)
    {s : ℝ} (hs : 0 < s) (hr : ‖t‖ ≤ ‖γ s‖) (he : A.outgoingPhase t γ s = 1) :
    HasDerivAt (fun u : ℝ => Real.log ‖γ u‖ - (P (t/γ u)).re - u) 0 s := by
  have hn := norm_pos_iff.mp ((norm_pos_iff.mpr ht).trans_le hr)
  have hw : t/γ s ∈ ball (-1:ℂ) 2 := in_outer_ball
    (by rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),one_mul]; exact hr)
    (fun h => (hγ.regular A.pos A.degree_top hm hs).1 ((div_eq_one_iff_eq hn).mp h).symm)
  have h := (A.chart_derivative ht hn hp hw).comp s
    (hγ.differentiableAt A.pos A.degree_top hm hs).hasDerivAt
  unfold outgoingPhase at he
  rw [he] at h
  have hg := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h).add_const
    (Real.log ‖γ s‖)).sub (hasDerivAt_id' s)
  simp only [Complex.reCLM_apply,Complex.one_re,sub_self] at hg
  apply hg.congr_of_eventuallyEq
  filter_upwards [hγ.2.1.continuousAt.eventually_ne hn] with u hu
  simp only [Pi.sub_apply,Function.comp_apply,Complex.reCLM_apply,Complex.sub_re,Complex.log_re,norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hn)]
  ring

end HeunSpectralTrees.Operator
