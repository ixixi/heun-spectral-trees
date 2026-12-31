module
public import HeunSpectralTrees.Phase.Velocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three endpoint values and the six slabs from the arc estimate. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase
open Real Set intervalIntegral

def LinearArc (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, f (a*t) = f 0 + (f a-f 0)*t

structure Slabs (a b x y z : ℝ) : Prop where
  seam : |x| ≤ 1
  right : |y| ≤ 1
  left : |z| ≤ 1
  avgRight : |x+y| ≤ 2*(1-a)
  avgLeft : |x+z| ≤ 2*(1-b)
  total : |(a+b)*x+a*y+b*z| ≤ 2*(a+b)*(1-(a+b))

theorem segment_area {f : ℝ → ℝ} {a : ℝ} (hl : LinearArc f a) :
    (∫ t in (0:ℝ)..a, f t) = a*((f 0 + f a)/2) := by
  have hv : arcMean f 0 a = (f 0 + f a)/2 := by
    calc
      _ = ∫ t in (0:ℝ)..1, f 0 + (f a-f 0)*t := by
        apply integral_congr
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        simpa using hl t ht
      _ = _ := by
        rw [integral_add (f := fun _ : ℝ => f 0) (g := fun t : ℝ => (f a-f 0)*t)
          intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) ..),
          integral_const_mul,integral_id,integral_const,smul_eq_mul]
        ring
  simpa only [hv,zero_add] using (arc_scale f 0 a).symm

theorem endpoints {f : ℝ → ℝ} {u a b : ℝ} (hf : Slopes f u)
    (hm : (∫ t in (0:ℝ)..1, f t) = 0) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b ≤ 1) (l : LinearArc f a) (r : LinearArc f (-b)) :
    Slabs a b (f 0) (f a) (f (-b)) := by
  have ha' := arc hf hm 0 (s := a) ⟨ha.le, by linarith⟩
  have hb' := arc hf hm (-b) (s := b) ⟨hb.le, by linarith⟩
  have hs' := arc hf hm (-b) (s := a+b) ⟨by linarith,hs⟩
  have e : (∫ t in (-b)..0, f t) = b*((f 0+f (-b))/2) := by
    rw [integral_symm,segment_area r,neg_mul,neg_neg]
  rw [zero_add,segment_area l,abs_mul,abs_of_pos ha,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at ha'
  rw [neg_add_cancel,e,abs_mul,abs_of_pos hb,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb'
  rw [show -b+(a+b)=a by ring, ← integral_add_adjacent_intervals
    (hf.cont.intervalIntegrable (-b) 0) (hf.cont.intervalIntegrable 0 a),e,segment_area l] at hs'
  refine ⟨pointwise hf hm _,pointwise hf hm _,pointwise hf hm _,?_,?_,?_⟩
  · linarith [(mul_le_mul_iff_right₀ ha).mp ha']
  · linarith [(mul_le_mul_iff_right₀ hb).mp hb']
  · rw [abs_le] at hs' ⊢
    constructor <;> linarith [hs'.1,hs'.2]

theorem segment_velocity {v : ℝ → ℝ} {a : ℝ} (h : LinearArc v (2*π*a)) (q u : ℝ) :
    LinearArc (velocity v q u) a := by
  intro t ht
  unfold velocity
  rw [mul_zero,← mul_assoc,h t ht]
  ring

theorem transport_endpoints {v : ℝ → ℝ} {p c a b : ℝ} (ht : Transport v c (p-c))
    (hc : 0 < c) (hp : c < p) (ha : 0 < a) (hb : 0 < b) (hs : a+b ≤ 1)
    (l : LinearArc v (2*π*a)) (r : LinearArc v (2*π*(-b))) :
    let f := velocity v (p-c) ((p-c)/p)
    Slabs a b (f 0) (f a) (f (-b)) :=
  endpoints (velocity_slopes ht hc hp) (velocity_zero ht.cont ..) ha hb hs
    (segment_velocity l _ _) (segment_velocity r _ _)

end HeunSpectralTrees.Phase
