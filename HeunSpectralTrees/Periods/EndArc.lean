module

public import HeunSpectralTrees.Periods.MoveIntegral
public import HeunSpectralTrees.Periods.Radial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The final radial tail in a reciprocal coordinate -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology

variable {k : ℕ} {w s t : ℂ} {Q : ℂ[X]} {x : ℝ}

def endFactor (k : ℕ) (Q : ℂ[X]) (s u : ℂ) :=
  (1-s*u)^((k:ℂ)⁻¹) / rootFactor k Q u

def endZ (w : ℂ) (x : ℝ) := ((x:ℂ)*w)⁻¹

def endY (k : ℕ) (Q : ℂ[X]) (w s : ℂ) (x : ℝ) :=
  (x:ℂ)*w*endFactor k Q s (x*w)

def endRegular (k : ℕ) (Q : ℂ[X]) (w s : ℂ) (x : ℝ) :=
  w * dslope (endFactor k Q s) 0 (x*w)

def endChange (k : ℕ) (Q : ℂ[X]) (w s : ℂ) (x : ℝ) :=
  -(k:ℂ)⁻¹*w*endFactor k Q s (x*w)/(1-s*(x*w))

def endRegion (k : ℕ) (Q : ℂ[X]) (t w : ℂ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, rootRegion k Q (x*w) ∧
    ∀ s ∈ closedBall t 1, 1-s*(x*w) ∈ Complex.slitPlane

theorem eventually_endRegion (k : ℕ) (hQ : Q.Monic) (t : ℂ) :
    ∀ᶠ w in 𝓝 0, endRegion k Q t w := by
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (rootRegion_near_zero k hQ)
  filter_upwards [closedBall_mem_nhds (0:ℂ) hr,
    ball_mem_nhds (0:ℂ) (by positivity : 0 < 1/(1+‖t‖))] with w hw hw'
  intro x hx
  have hu : ‖(x:ℂ)*w‖ ≤ ‖w‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2
  rw [mem_closedBall,dist_zero_right] at hw
  refine ⟨hr' (mem_closedBall.mpr (by rw [dist_zero_right]; exact hu.trans hw)),?_⟩
  intro s hs
  apply Complex.ball_one_subset_slitPlane
  rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul]
  rw [mem_ball,dist_zero_right,lt_div_iff₀ (by positivity),mul_comm] at hw'
  have hs' : ‖s‖ ≤ 1+‖t‖ := by
    rw [mem_closedBall,dist_eq_norm] at hs
    linarith [norm_sub_norm_le s t]
  exact lt_of_le_of_lt (mul_le_mul hs' hu (norm_nonneg _) (by positivity)) hw'

theorem endFactor_zero (k : ℕ) (hQ : Q.Monic) (s : ℂ) : endFactor k Q s 0 = 1 := by
  simp [endFactor,rootFactor,eval_zero_reverse hQ]

theorem endFactor_analytic (hk : 0 < k) {u : ℂ} (hu : rootRegion k Q u)
    (hs : 1-s*u ∈ Complex.slitPlane) :
    AnalyticAt ℂ (endFactor k Q s) u := by
  exact ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).cpow
    analyticAt_const hs).div (rootFactor_analytic k hu.1) (hu.nonzero hk)

theorem end_cover (hk : 0 < k) (hd : Q.natDegree = k+1) (hw : w ≠ 0) (hx : 0 < x)
    (hr : rootRegion k Q (x*w)) (s : ℂ) :
    Q.eval (endZ w x) * endY k Q w s x ^ k = endZ w x-s := by
  have hxn := Complex.ofReal_ne_zero.mpr hx.ne'
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') hw
  have hm := hr.nonzero hk
  let _ : Invertible ((x:ℂ)*w)⁻¹ := invertibleOfNonzero (inv_ne_zero hn)
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) ((x:ℂ)*w)⁻¹ Q
  rw [invOf_eq_inv,inv_inv,eval₂_id,eval₂_id,hd,← rootFactor_pow hk] at h
  rw [endZ,endY,endFactor,← h,mul_pow,div_pow,Complex.cpow_nat_inv_pow _ hk.ne',pow_succ,inv_pow]
  field_simp

theorem endZ_deriv (hw : w ≠ 0) (hx : 0 < x) :
    deriv (endZ w) x = -w/((x:ℂ)*w)^2 := by
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') hw
  have hd : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 x := by simpa using (hasDerivAt_id' x).ofReal_comp
  have h := ((hd.mul_const w).inv hn).deriv
  rw [one_mul] at h
  exact h

theorem end_omega (k : ℕ) (Q : ℂ[X]) (hw : w ≠ 0) (s : ℂ) (hx : 0 < x) :
    omegaDensity (endZ w) (endY k Q w s) x = -endFactor k Q s (x*w) / x := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [omegaDensity,endY,endZ_deriv hw hx]
  field_simp

theorem end_eta (k : ℕ) (Q : ℂ[X]) (hw : w ≠ 0) (s : ℂ) (hx : 0 < x) :
    (k:ℂ)⁻¹ * pathDensity s (endZ w) (endY k Q w s) x = endChange k Q w s x := by
  have hn := Complex.ofReal_ne_zero.mpr hx.ne'
  have hu := mul_ne_zero hn hw
  rw [pathDensity,div_mul_eq_mul_div,← omegaDensity,end_omega k Q hw s hx,endZ,endChange,
    show ((x:ℂ)*w)⁻¹-s = (1-s*(x*w))/(x*w) by field_simp]
  rw [div_div_eq_mul_div]
  by_cases he : 1-s*(x*w) = 0
  · simp [he]
  field_simp

end HeunSpectralTrees.Periods
