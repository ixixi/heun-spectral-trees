module

public import HeunSpectralTrees.Main.CancelMetric
public import HeunSpectralTrees.Geometry.Ray
import Mathlib.Tactic.Linarith

/-! # The height as one simple root varies and the other roots stay fixed -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar

open MeasureTheory Set Filter Polynomial Geometry
open scoped Interval Topology

variable {k : ℕ} {P : ℂ[X]} {u t z : ℂ} {γ : ℝ → ℂ}

/-- Admissible positions of the moving root. -/
structure RegularStart (k : ℕ) (P : ℂ[X]) (t : ℂ) : Prop where
  degree : (moving P t).natDegree = k+1
  monic : (moving P t).Monic
  mult : ∀ z, (moving P t).rootMultiplicity z < k
  nonzero : P.eval t ≠ 0

def startHeight (k : ℕ) (P : ℂ[X]) (t : ℂ) : ℝ :=
  metricHeight k (moving P t) t

theorem exterior_cancel (k : ℕ) (P : ℂ[X]) (t : ℂ) (hz : ‖t‖ < ‖z‖) :
    endHeight k (moving P t) t z =
      Real.log ‖z‖ - ∫ y in Ioi (1:ℝ),
        let w := (y:ℂ)*z
        (((w ^ k / P.eval w) ^ (1/(k:ℂ))).re - 1) / y := by
  unfold endHeight
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy' : 1 < y := hy
  have h : (y:ℂ)*z ≠ t := ne_of_apply_ne norm (ne_of_gt (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hy')]
    exact hz.trans_le (le_mul_of_one_le_left (norm_nonneg _) hy'.le)))
  dsimp
  rw [moving,eval_mul,eval_sub,eval_X,eval_C,mul_comm (_ - t),
    mul_div_mul_right _ _ (sub_ne_zero.mpr h)]

theorem RegularStart.calibration (ht : RegularStart k P t) (hu : RegularStart k P u)
    (hk : 0 < k) (hγ : IsShortestRay k (moving P t) t γ)
    {s : ℝ} (hs : 0 ≤ s) :
    startHeight k P t + s ≤ startHeight k P u + distanceTo k (moving P u) u u {γ s} := by
  have he := hγ.escape hk ht.degree ht.monic ht.mult
  have ha : Tendsto (fun r : ℝ => r + startHeight k P t) atTop atTop :=
    tendsto_atTop.2 fun B => (eventually_ge_atTop (B - startHeight k P t)).mono
      fun _ h => sub_le_iff_le_add.mp h
  obtain ⟨r,hr,hl,hr',h₁,h₂,h₃⟩ := ((hγ.eventually_height hk ht.degree ht.monic ht.mult).and
    ((ha.eventually (eventually_regularLevel hk hu.degree hu.monic u)).and
    ((eventually_ge_atTop s).and ((he.eventually (eventually_gt_atTop ‖t‖)).and
    ((he.eventually (eventually_gt_atTop ‖u‖)).and
    (he.eventually (eventually_ge_atTop (endRadius (moving P u) u)))))))).exists
  have hmem : γ r ∈ highLevel k (moving P u) u (r + startHeight k P t) :=
    ⟨h₃, (exterior_cancel k P u h₂).trans ((exterior_cancel k P t h₁).symm.trans hr.2)⟩
  have h := (distanceTo_le_point hk hu.degree hu.mult u u hmem).trans
    (distanceTo_triangle hk hu.degree hu.mult u u (γ s) (γ r))
  rw [cancel_distance k P u t (γ s),hγ.2.2.1 s r hs hr'] at h
  have hu' := hl.height hk hu.degree hu.monic hu.mult
  unfold levelCost at hu'
  change _ ≤ metricHeight k (moving P u) u + _
  linarith

theorem RegularStart.bound (ht : RegularStart k P t) (hu : RegularStart k P u)
    (hk : 0 < k) :
    startHeight k P t ≤ startHeight k P u + distanceTo k (moving P u) u u {t} := by
  obtain ⟨γ,hγ,_⟩ := exists_shortestRay hk ht.degree ht.monic ht.mult t
  simpa only [add_zero,hγ.1 0 le_rfl] using ht.calibration hu hk hγ (s := 0) le_rfl

end HeunSpectralTrees.Planar
