module
public import HeunSpectralTrees.LowContact.Rim
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp

/-! # The pole integral on a straight side avoiding a ray -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set MeasureTheory Filter
open scoped Topology


variable {p q a b : ℂ}

def kernel (a z : ℂ) := (z-a)⁻¹

theorem edge_log (hb : b ≠ 0)
    (h : ∀ t ∈ time, b*(side p q t-a) ∈ Complex.slitPlane) :
    edge (kernel a) p q = Complex.log (b*(q-a))-Complex.log (b*(p-a)) := by
  let F := fun z : ℂ => Complex.log (b*(z-a))
  have hf (t : ℝ) (ht : t ∈ time) : HasDerivAt F (kernel a (side p q t)) (side p q t) := by
    have he := (((hasDerivAt_id' (side p q t)).sub_const a).const_mul b).clog (h t ht)
    simpa only [kernel,mul_div_mul_left _ _ hb,one_div] using he
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun t => F (side p q t)) ((q-p)*kernel a (side p q t)) t := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hb' : HasDerivAt (fun z : ℂ => p+z*(q-p)) (q-p) (t:ℂ) := by
      simpa using (((hasDerivAt_id' (t:ℂ)).mul_const (q-p)).const_add p)
    rw [mul_comm]
    exact ((hf t ht).comp (t:ℂ) hb').comp_ofReal
  have hi : IntervalIntegrable (fun t => (q-p)*kernel a (side p q t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply continuousOn_const.mul
    intro t ht
    have hh : side p q t-a ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero (h t ht))
    exact ((show ContinuousAt (fun r => side p q r-a) t by unfold side;fun_prop).inv₀ hh).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at he
  simpa [F,edge,pieceMeasure,side] using he

end HeunSpectralTrees.LowContact.Hull
