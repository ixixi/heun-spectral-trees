module
public import HeunSpectralTrees.Phase.Arc
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! From the derivative bounds on transport to the estimates on arcs. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase
open Real Set intervalIntegral

/-- A continuous velocity with the one-sided derivatives of the sector on the right. -/
structure Transport (v : ℝ → ℝ) (b q : ℝ) : Prop where
  cont : Continuous v
  period : Function.Periodic v (2*π)
  deriv : ∀ x, ∃ d ∈ Icc (-q) b, HasDerivWithinAt v d (Ici x) x

theorem secant_upper {f : ℝ → ℝ} {c : ℝ} (hc : Continuous f)
    (hd : ∀ x, ∃ d, d ≤ c ∧ HasDerivWithinAt f d (Ici x) x)
    {x y : ℝ} (h : x ≤ y) : f y-f x ≤ c*(y-x) := by
  choose d hdc hd using hd
  have hh : ∀ t, HasDerivWithinAt (fun t => f x + c*(t-x)) c (Ici t) t := by
    intro t
    simpa using (((((hasDerivAt_id' t).sub_const x).const_mul c).const_add (f x)).hasDerivWithinAt
      (s := Ici t))
  have hh' := image_le_of_deriv_right_le_deriv_boundary (a := x) (b := y)
    (f := f) (f' := d) (B := fun t => f x + c*(t-x)) (B' := fun _ => c)
    hc.continuousOn (fun t _ => hd t) (by simp) (by fun_prop)
    (fun t _ => hh t) (fun t _ => hdc t) (x := y) ⟨h,le_rfl⟩
  linarith

theorem secants {v : ℝ → ℝ} {b q x y : ℝ} (ht : Transport v b q) (h : x ≤ y) :
    v y-v x ≤ b*(y-x) ∧ v x-v y ≤ q*(y-x) := by
  constructor
  · refine secant_upper ht.cont ?_ h
    intro t
    obtain ⟨d,hd,hv⟩ := ht.deriv t
    exact ⟨d,hd.2,hv⟩
  · have hh : (fun t => -v t) y - (fun t => -v t) x ≤ q*(y-x) := by
      refine secant_upper ht.cont.neg ?_ h
      intro t
      obtain ⟨d,hd,hv⟩ := ht.deriv t
      exact ⟨-d,by linarith [hd.1],hv.neg⟩
    linarith

/-- The angular mean in fraction-of-turn coordinates. -/
def velocityMean (v : ℝ → ℝ) : ℝ := ∫ w in (0:ℝ)..1, v (2*π*w)

def velocity (v : ℝ → ℝ) (q u t : ℝ) : ℝ :=
  (velocityMean v - v (2*π*t))/(π*q*(1-u))

theorem velocity_zero {v : ℝ → ℝ} (hc : Continuous v) (q u : ℝ) :
    (∫ w in (0:ℝ)..1, velocity v q u w) = 0 := by
  unfold velocity
  have hd : Continuous (fun w : ℝ => v (2*π*w)) := by fun_prop
  rw [integral_div,integral_sub intervalIntegrable_const (hd.intervalIntegrable ..)]
  simp [velocityMean]

theorem velocity_slopes {v : ℝ → ℝ} {p b : ℝ} (ht : Transport v b (p-b))
    (hb : 0 < b) (hp : b < p) :
    Slopes (velocity v (p-b) ((p-b)/p)) ((p-b)/p) := by
  have hp' := hb.trans hp
  have hq := sub_pos.mpr hp
  have hu : (p-b)/p < 1 := (div_lt_one hp').mpr (by linarith)
  have den := mul_pos (mul_pos pi_pos hq) (sub_pos.mpr hu)
  have hc := ht.cont
  constructor
  · unfold velocity
    fun_prop
  · intro x
    unfold velocity
    rw [mul_add,mul_one,ht.period]
  · exact div_pos hq hp'
  · exact hu
  · intro x y h
    have h' := (secants ht (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*π))).2
    unfold velocity
    rw [← sub_div,div_mul_eq_mul_div,(div_le_iff₀ den)]
    linarith only [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hu.le)]
  · intro x y h
    have h' := (secants ht (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*π))).1
    unfold velocity
    rw [← sub_div,div_mul_eq_mul_div,(div_le_iff₀ den)]
    have e : 1-(p-b)/p = b/p := by field_simp; ring
    rw [e]
    field_simp
    linarith only [h']

theorem velocity_bound {v : ℝ → ℝ} {p b : ℝ} (ht : Transport v b (p-b))
    (hb : 0 < b) (hp : b < p) (θ : ℝ) :
    |velocityMean v - v θ| ≤ π*(p-b)*(1-(p-b)/p) := by
  have hs := velocity_slopes ht hb hp
  have h := pointwise hs (velocity_zero ht.cont ..) (θ/(2*π))
  unfold velocity at h
  have hpos := mul_pos (mul_pos pi_pos (sub_pos.mpr hp)) (sub_pos.mpr hs.lt)
  rw [mul_div_cancel₀ θ (by positivity : (2:ℝ)*π ≠ 0),abs_div,abs_of_pos hpos,
    div_le_one hpos] at h
  exact h

end HeunSpectralTrees.Phase
