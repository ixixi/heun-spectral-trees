module

public import HeunSpectralTrees.Geometry.Exterior
public import HeunSpectralTrees.Geometry.Subarc
public import HeunSpectralTrees.Geometry.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Properness of the moving metric -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Metric

variable {k : ℕ} {Q : Polynomial ℂ}

theorem norm_endFactor (hk : 0 < k) (hd : Q.natDegree = k+1) (t : ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    ‖endFactor k Q t z⁻¹‖ = ‖z‖ * density k Q t z := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [← endFactor_inv hd t hz, show (1 : ℂ) / k = ((1 / (k : ℝ) : ℝ) : ℂ) by simp,
    Complex.norm_cpow_real, mul_div_assoc, norm_mul, norm_pow, density,
    Real.mul_rpow (by positivity) (norm_nonneg _),
    ← Real.rpow_natCast_mul (norm_nonneg _), mul_div_cancel₀ _ hk'.ne', Real.rpow_one]

theorem end_density_lower (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (t : ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → 1/2 ≤ ‖z‖ * density k Q t z := by
  obtain ⟨C,R,hC,hR,h⟩ := endFactor_bound k hQ t
  refine ⟨R+2*C,by positivity,fun z hz => ?_⟩
  have hz' : R < ‖z‖ := by linarith
  have hsmall : C / ‖z‖ ≤ 1/2 := (div_le_iff₀ (hR.trans hz')).mpr (by linarith)
  have he := norm_sub_norm_le (1 : ℂ) (endFactor k Q t z⁻¹)
  rw [norm_one, norm_sub_rev] at he
  rw [← norm_endFactor hk hd t (norm_pos_iff.mp (hR.trans hz'))]
  linarith [(h z hz').trans hsmall]

/-- Each step from radius R to radius 5R costs at least an eighth.
The comparison annulus is centered at the first marked intermediate point. -/
theorem annular_step {t y w : ℂ} {R : ℝ} (hR : 0 < R)
    (h : ∀ z : ℂ, R ≤ ‖z‖ → 1/2 ≤ ‖z‖ * density k Q t z)
    (hy : ‖y‖ = R) (hw : 5*R ≤ ‖w‖)
    {u : ℝ} (hu : u ∈ pathCosts k Q t y {w}) : 1/8 ≤ u := by
  have he : 1/8 = (1/(8*R)) * (3*R - 2*R) := by field_simp; ring
  rw [he]
  apply crossing_cost (by positivity) (by positivity) _ _ hu
  · have := norm_sub_norm_le w y
    linarith
  · intro z hz hz'
    have h₁ := norm_sub_le z y
    have h₂ := norm_sub_norm_le z y
    have hlow := h z (by linarith)
    have hhigh := mul_le_mul_of_nonneg_right (show ‖z‖ ≤ 4*R by linarith)
      (density_nonneg k Q t z)
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem escape_cost {t : ℂ} {R : ℝ} (hR : 0 < R)
    (h : ∀ z : ℂ, R ≤ ‖z‖ → 1/2 ≤ ‖z‖ * density k Q t z)
    (n : ℕ) (w : ℂ) (hw : 5^n * R ≤ ‖w‖) (u : ℝ)
    (hu : u ∈ pathCosts k Q t 0 {w}) : (n : ℝ)/8 ≤ u := by
  induction n generalizing w u with
  | zero => simpa using cost_nonneg k Q t 0 {w} u hu
  | succ n ih =>
    let r := (5:ℝ)^n * R
    have hr : 0 < r := by unfold r; positivity
    have hr' : R ≤ r := le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))
    rw [pow_succ', mul_assoc] at hw
    change 5*r ≤ ‖w‖ at hw
    obtain ⟨y,a,b,hy,ha,hb,hab⟩ :=
      split_cost hu continuous_norm (show ‖(0:ℂ)‖ ≤ r by simpa using hr.le)
        (show r ≤ ‖w‖ by linarith)
    have h₁ := ih y hy.ge a ha
    have h₂ := annular_step hr (fun z hz => h z (hr'.trans hz)) hy hw hb
    rw [Nat.cast_succ]
    linarith

/-- Closed bounded sets for the moving metric are bounded in the plane. -/
theorem compact_metric_ball (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (t z : ℂ) (B : ℝ) :
    IsCompact {w : ℂ | distanceTo k Q t z {w} ≤ B} := by
  obtain ⟨R,hR,h⟩ := end_density_lower hk hd hQ t
  obtain ⟨n,hm'⟩ := exists_nat_gt (8 * (B + distanceTo k Q t 0 {z}))
  have hcont : Continuous (fun w => distanceTo k Q t z {w}) :=
    (continuous_distanceTo hk hd hm t).comp (continuous_const.prodMk continuous_id)
  refine (isCompact_closedBall (0:ℂ) (5^n * R)).of_isClosed_subset
    (isClosed_le hcont continuous_const) ?_
  intro w hw
  rw [mem_closedBall, dist_zero_right]
  by_contra! hs
  have hlow : (n:ℝ)/8 ≤ distanceTo k Q t 0 {w} :=
    le_csInf (pathCosts_nonempty hk hd hm t 0 w) (escape_cost hR h n w hs.le)
  change distanceTo k Q t z {w} ≤ B at hw
  linarith [distanceTo_triangle hk hd hm t 0 z w]

end HeunSpectralTrees.Geometry
