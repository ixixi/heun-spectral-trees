module

public import HeunSpectralTrees.Periods.Slice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The fixed-ray integral between two arclength samples -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {r R x : ℝ} {s : ℂ}

def shiftSpeed (k : ℕ) (t : ℂ) (γ : ℝ → ℂ) (s : ℂ) (x : ℝ) :=
  shiftFactor t s γ x ^ (k:ℂ)⁻¹

def liftSpeed (k : ℕ) (t : ℂ) (γ : ℝ → ℂ) (s : ℂ) (x : ℝ) :=
  (deriv γ x)⁻¹ * shiftSpeed k t γ s x

theorem liftSpeed_eq (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hx : 0 < x) (s : ℂ) :
    liftSpeed k p.2 γ s x * deriv γ x = shiftSpeed k p.2 γ s x := by
  have hn := hγ.velocity_ne_zero hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial p.1) hm hx
  rw [liftSpeed,mul_right_comm,inv_mul_cancel₀ hn,one_mul]

theorem liftSpeed_power (hγ : RayAt p γ) (hk : 2 ≤ k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hx : 0 < x) (s : ℂ) :
    liftSpeed k p.2 γ s x ^ k = (γ x-s)/(rootPolynomial p.1).eval (γ x) := by
  have hk' : 0 < k := by omega
  have hn := hγ.velocity_ne_zero hk' (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial p.1) hm hx
  obtain ⟨ha,hb⟩ := hγ.regular hk' (natDegree_rootPolynomial p.1) hm hx
  apply (eq_div_iff hb).mpr
  rw [mul_comm]
  apply shifted_cover (z := γ) (y := fun x => (deriv γ x)⁻¹) s hk (sub_ne_zero.mpr ha)
  rw [← hγ.arclength hk' (natDegree_rootPolynomial p.1) (monic_rootPolynomial p.1) hm hx,
    inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hn),mul_one]

theorem shiftFactor_joint (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hx : 0 < x) :
    Tendsto (Function.uncurry (fun s => shiftFactor p.2 s γ)) (𝓝 (p.2,x)) (𝓝 1) := by
  have hn := (hγ.regular hk (natDegree_rootPolynomial p.1) hm hx).1
  have h : ContinuousAt (Function.uncurry (fun s => shiftFactor p.2 s γ)) (p.2,x) :=
    continuousAt_const.sub ((continuousAt_fst.sub continuousAt_const).mul
      (((hγ.2.1.comp continuous_snd).continuousAt.sub continuousAt_const).inv₀
       (sub_ne_zero.mpr hn)))
  simpa [Function.uncurry,shiftFactor] using h.tendsto

theorem shiftSpeed_integrable (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hr : 0 < r) (hR : r ≤ R) :
    ∀ᶠ s in 𝓝 p.2, IntervalIntegrable (shiftSpeed k p.2 γ s) volume r R := by
  have h₀ : ∀ᶠ s in 𝓝 p.2, ∀ x ∈ Icc r R, shiftFactor p.2 s γ x ∈ slitPlane :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx =>
      (shiftFactor_joint hγ hk hm (hr.trans_le hx.1)).eventually
        (isOpen_slitPlane.eventually_mem one_mem_slitPlane)
  filter_upwards [h₀] with s hs
  apply ContinuousOn.intervalIntegrable_of_Icc hR
  intro x hx
  have hn := (hγ.regular hk (natDegree_rootPolynomial p.1) hm (hr.trans_le hx.1)).1
  have h : ContinuousAt (shiftFactor p.2 s γ) x :=
    continuousAt_const.sub (continuousAt_const.mul
      ((hγ.2.1.continuousAt.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hn)))
  exact (h.cpow continuousAt_const (hs _ hx)).continuousWithinAt

theorem shifted_middle_action (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hr : 0 < r) (hR : r ≤ R) (s : ℂ) :
    actionGerm k p.2 (rayArc γ r R) (rayLift γ r R) s =
      ∫ x in r..R, shiftSpeed k p.2 γ s x := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
    (shiftSpeed k p.2 γ s) (R-r) r
  rw [mul_zero,add_zero,mul_one,add_sub_cancel] at h
  rw [action_integral,← h,intervalIntegral.integral_of_le zero_le_one,
    ← restrict_Ioo_eq_restrict_Ioc,← integral_smul]
  apply integral_congr_ae
  filter_upwards [show Ioo (0:ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo]
    with x hx
  have hu := Ioo_subset_Icc_self hx
  have hv := liftSpeed_eq hγ hk hm (rayTime_pos hr hR hu) s
  rw [omegaDensity,(rayArc_derivative hγ hk (natDegree_rootPolynomial p.1) hm hr hR hu).deriv,
    ← mul_assoc,real_smul,mul_comm (R-r) x,mul_comm (↑(R-r:ℝ) : ℂ)]
  exact congrArg (· * (↑(R-r:ℝ) : ℂ)) hv

end HeunSpectralTrees.Periods
