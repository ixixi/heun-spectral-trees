module

public import HeunSpectralTrees.Main.RayConnection
public import HeunSpectralTrees.Main.RayHol
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smooth cutoffs and their transition annuli -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Set Filter Topology Metric

variable {x z : ℂ} {r : ℝ}

def model : ContDiffBump (0:ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩

def bump (z : ℂ) : ℂ := model z

def radial (x : ℂ) (r : ℝ) (z : ℂ) : ℂ := bump (r⁻¹ • (z-x))

theorem bump_smooth : ContDiff ℝ 1 bump := Complex.ofRealCLM.contDiff.comp model.contDiff

theorem radial_smooth (x : ℂ) (r : ℝ) : ContDiff ℝ 1 (radial x r) :=
  bump_smooth.comp (show ContDiff ℝ 1 (fun z : ℂ => r⁻¹ • (z-x)) by fun_prop)

theorem radial_range (x : ℂ) (r : ℝ) (z : ℂ) : ∃ a ∈ Icc (0:ℝ) 1, radial x r z = a :=
  ⟨_,⟨model.nonneg,model.le_one⟩,rfl⟩

theorem radial_one (hr : 0 < r) (hz : ‖z-x‖ ≤ r/2) : radial x r z = 1 := by
  have hh : r⁻¹ • (z-x) ∈ closedBall (0:ℂ) model.rIn := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,
      inv_mul_eq_div,div_le_iff₀ hr]
    change ‖z-x‖ ≤ 1/2*r
    linarith
  rw [radial,bump,model.one_of_mem_closedBall hh,Complex.ofReal_one]

theorem radial_zero (hr : 0 < r) (hz : r ≤ ‖z-x‖) : radial x r z = 0 := by
  have hh : model.rOut ≤ dist (r⁻¹ • (z-x)) (0:ℂ) := by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,
      inv_mul_eq_div,le_div_iff₀ hr]
    exact (one_mul _).le.trans hz
  rw [radial,bump,model.zero_of_le_dist hh,Complex.ofReal_zero]

theorem radial_compact (x : ℂ) (hr : 0 < r) : HasCompactSupport (radial x r) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) fun z hz => ?_
  rw [mem_closedBall,dist_eq_norm]
  exact le_of_not_ge fun h => hz (radial_zero hr h)

theorem radial_derivative_range (hr : 0 < r) (hz : holTest (radial x r) z ≠ 0) :
    r/2 ≤ ‖z-x‖ ∧ ‖z-x‖ ≤ r := by
  have ht : Continuous (fun z : ℂ => ‖z-x‖) := by fun_prop
  constructor
  · by_contra! h
    have he : radial x r =ᶠ[𝓝 z] fun _ => 1 :=
      (ht.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hw => radial_one hr hw.le
    exact hz (by rw [hol_congr he];simp [holTest])
  · by_contra! h
    have he : radial x r =ᶠ[𝓝 z] fun _ => 0 :=
      (ht.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hw => radial_zero hr hw.le
    exact hz (by rw [hol_congr he];simp [holTest])

theorem radial_hol (x : ℂ) (r : ℝ) (z : ℂ) :
    holTest (radial x r) z = (r⁻¹:ℝ) • holTest bump (r⁻¹ • (z-x)) := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x).const_smul r⁻¹
  have hd := ((bump_smooth.differentiable one_ne_zero _).hasFDerivAt).comp z h
  have he : fderiv ℝ (radial x r) z = _ := hd.fderiv
  rw [holTest,he,holTest]
  change fderiv ℝ bump _ (r⁻¹ • (1:ℂ)) - Complex.I * fderiv ℝ bump _ (r⁻¹ • Complex.I) = _
  rw [map_smul,map_smul,smul_sub,mul_smul_comm]
  rfl

theorem radial_bound : ∃ A : ℝ, 0 < A ∧ ∀ x r z, 0 < r → ‖holTest (radial x r) z‖ ≤ A / r := by
  have hc : HasCompactSupport bump := model.hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)
  obtain ⟨hh,hp⟩ := holTest_regular hc bump_smooth
  obtain ⟨B,hB⟩ := hh.isCompact.exists_bound_of_continuousOn hp.continuousOn
  refine ⟨max B 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro x r z hr
  rw [radial_hol,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hr.le
  by_cases h : holTest bump (r⁻¹ • (z-x)) = 0
  · rw [h,norm_zero];exact zero_le_one.trans (le_max_right _ _)
  exact (hB _ (subset_tsupport _ h)).trans (le_max_left _ _)

end HeunSpectralTrees.Energy
