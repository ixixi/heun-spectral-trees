module

public import HeunSpectralTrees.Geometry.CompareMarks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Upper growth bound for distances to the end -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter MeasureTheory Metric
open scoped Topology Interval

variable {k : ℕ} {Q : Polynomial ℂ} {t w : ℂ} {R : ℝ}

theorem end_density_upper (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (t : ℂ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖ * density k Q t z ≤ 2 := by
  obtain ⟨C,A,hC,hA,h⟩ := endFactor_bound k hQ t
  refine ⟨1+A+C,by linarith,fun z hz => ?_⟩
  have hz' : A < ‖z‖ := by linarith
  have hsmall : C / ‖z‖ ≤ 1 := (div_le_iff₀ (hA.trans hz')).mpr (by linarith)
  have he := norm_sub_norm_le (endFactor k Q t z⁻¹) (1:ℂ)
  rw [norm_one] at he
  rw [← norm_endFactor hk hd t (norm_pos_iff.mp (hA.trans hz'))]
  linarith [(h z hz').trans hsmall]

theorem radial_route (hR : 0 < R)
    (h : ∀ z : ℂ, R ≤ ‖z‖ → ‖z‖ * density k Q t z ≤ 2)
    (hw : R ≤ ‖w‖) :
    ∃ z : ℂ, ‖z‖ = R ∧ distanceTo k Q t z {w} ≤ 2 * Real.log (‖w‖ / R) := by
  have hw' := hR.trans_le hw
  let v := w/(‖w‖:ℂ)
  let z := (R:ℂ)*v
  let L := ‖w‖-R
  have hL : 0 ≤ L := sub_nonneg.mpr hw
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw',div_self hw'.ne']
  have hz : ‖z‖ = R := by
    unfold z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,hv,mul_one]
  have he : z + (L:ℂ)*v = w := by
    unfold z L v
    rw [← add_mul,← Complex.ofReal_add,add_sub_cancel,mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr hw'.ne')]
  let f := fun s : ℝ => density k Q t (z+(s:ℂ)*v)
  have hmeas : Measurable f := by
    have hq : Measurable (fun s : ℂ => Q.eval s) := Q.continuous.measurable
    unfold f density
    fun_prop
  have hi : IntervalIntegrable (fun s : ℝ => (s+R)⁻¹) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc hL (continuousOn_inv₀.comp
      (continuousOn_id.add continuousOn_const) (fun s hs => (add_pos_of_nonneg_of_pos hs.1 hR).ne'))
  obtain ⟨hf,hf'⟩ := interval_comparison hL hmeas (fun _ => density_nonneg _ _ _ _) (hi.const_mul 2)
    (by
      intro s hs
      have hs' := add_pos hs.1 hR
      have he' : ‖z+(s:ℂ)*v‖ = s+R := by
        unfold z
        rw [← add_mul,← Complex.ofReal_add,add_comm R,norm_mul,hv,mul_one,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs']
      have hh := h (z+(s:ℂ)*v) (by rw [he']; exact le_add_of_nonneg_left hs.1.le)
      rw [he'] at hh
      rw [← div_eq_mul_inv,le_div_iff₀' hs']
      exact hh)
  have hcost := distanceTo_le_chord k Q t z v hv hL hf
  rw [he] at hcost
  refine ⟨z,hz,hcost.trans (hf'.trans_eq ?_)⟩
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun s : ℝ => s⁻¹) R,
    zero_add,show L+R = ‖w‖ from sub_add_cancel _ _,integral_inv_of_pos hR hw']

/-- The quadratic bound is designed to make the perturbation from
moving the mark summable along arbitrarily long minimizing arcs. -/
theorem distance_growth (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t : ℂ) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : ℂ,
      (1+distanceTo k Q t t {w})^2 ≤ B * (1+‖w-t‖) := by
  obtain ⟨R,hR,hρ⟩ := end_density_upper hk hd hQ t
  have hR₀ := zero_lt_one.trans_le hR
  let D := fun w => distanceTo k Q t t {w}
  have hc : Continuous D :=
    (continuous_distanceTo hk hd hm t).comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,_,hmax⟩ := (isCompact_closedBall (0:ℂ) R).exists_isMaxOn
    ⟨0,mem_closedBall_self hR₀.le⟩ hc.continuousOn
  have hbound (w : ℂ) : D w ≤ D x + 4*Real.sqrt ‖w‖ := by
    rcases le_total ‖w‖ R with hw|hw
    · exact (hmax (show w ∈ closedBall (0:ℂ) R by simpa using hw)).trans
        (le_add_of_nonneg_right (by positivity))
    obtain ⟨z,hz,he⟩ := radial_route hR₀ hρ hw
    have hz' := hmax (show z ∈ closedBall (0:ℂ) R by simpa using hz.le)
    have hw' := hR₀.trans_le hw
    have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hw')
    rw [Real.log_sqrt hw'.le] at hlog
    rw [Real.log_div hw'.ne' hR₀.ne'] at he
    exact (distanceTo_triangle hk hd hm t t z w).trans (add_le_add hz'
      (by linarith [Real.log_nonneg hR]))
  let A := 2*(1+D x)^2 + 32*‖t‖ + 32
  have hA : 32 ≤ A := by unfold A; nlinarith [norm_nonneg t]
  refine ⟨A,by linarith,fun w => ?_⟩
  have h₁ := norm_sub_norm_le w t
  have h₂ := Real.sq_sqrt (norm_nonneg w)
  have h₃ := sq_le_sq₀ (show 0 ≤ 1 + D w from
    add_nonneg zero_le_one (distanceTo_nonneg _ _ _ _ _))
    (show 0 ≤ 1 + (D x + 4*Real.sqrt ‖w‖) by
      have : 0 ≤ D x := distanceTo_nonneg _ _ _ _ _
      positivity)
  apply (h₃.mpr (add_le_add le_rfl (hbound w))).trans
  rw [mul_add,mul_one]
  have hh := mul_le_mul_of_nonneg_right hA (norm_nonneg (w-t))
  unfold A at *
  nlinarith [sq_nonneg ((1 + D x)-4*Real.sqrt ‖w‖)]

end HeunSpectralTrees.Geometry
