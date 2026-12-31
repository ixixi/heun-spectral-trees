module
public import HeunSpectralTrees.Velocity.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! From the occupation estimate to the sharp variance constant. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Velocity
open Set Real intervalIntegral

theorem centered {f : ℝ → ℝ} (hf : Continuous f) (c r : ℝ) :
    let μ := ∫ t in (0:ℝ)..1, f t
    (∫ t in (0:ℝ)..1, (f t-μ)^2) + (μ-c)^2 + (∫ t in (0:ℝ)..1, gap c r (f t)) = r^2 := by
  let μ := ∫ t in (0:ℝ)..1, f t
  have h : (∫ t in (0:ℝ)..1, (f t-μ)^2) + (∫ t in (0:ℝ)..1, gap c r (f t)) =
      r^2-(μ-c)^2 := by
    rw [← integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
      (Continuous.intervalIntegrable (by unfold gap; fun_prop) ..)]
    calc
      _ = ∫ t in (0:ℝ)..1, (r^2+μ^2-c^2)+2*(c-μ)*f t := by
        apply integral_congr
        intro t _
        dsimp only
        unfold gap
        ring
      _ = _ := by
        rw [integral_add intervalIntegrable_const (hf.intervalIntegrable (0:ℝ) 1 |>.const_mul (2*(c-μ))),
          integral_const_mul,integral_const,smul_eq_mul]
        unfold μ
        ring
  dsimp only
  unfold μ at h
  linarith only [h]

theorem variance {f : ℝ → ℝ} {A B h : ℝ} (hc : Continuous f) (hp : Function.Periodic f 1)
    (hd : ∀ t, ∃ d ∈ Icc (-B) A, HasDerivWithinAt f d (Ici t) t)
    (hA : 0 < A) (hB : 0 < B) (hh : 0 < h) (he : h*(1/A+1/B) = 1/2) :
    let μ := ∫ t in (0:ℝ)..1, f t
    (∫ t in (0:ℝ)..1, (f t-μ)^2) ≤ h^2/3 := by
  obtain ⟨c,r,hr,he'⟩ := occupancy hc hp hd hA hB
  have hu := mul_le_mul_of_nonneg_left he' hh.le
  rw [mul_left_comm,he] at hu
  have hm := centered hc c r
  dsimp only at hm ⊢
  apply (mul_le_mul_iff_right₀ hh).mp
  linarith only [hu,congrArg (h*·) hm,
    mul_nonneg hh.le (sq_nonneg ((∫ t in (0:ℝ)..1, f t)-c)),
    mul_nonneg (sq_nonneg (h-r)) (show 0 ≤ h+2*r by positivity)]

theorem velocity_variance {v : ℝ → ℝ} {p b : ℝ} (ht : Phase.Transport v b (p-b))
    (hb : 0 < b) (hp : b < p) :
    (∫ t in (0:ℝ)..1, (v (2*π*t)-Phase.velocityMean v)^2) ≤
      (π*(p-b)*(1-(p-b)/p))^2/3 := by
  let f := fun t => v (2*π*t)
  have hq := sub_pos.mpr hp
  have hp' := hb.trans hp
  have hu : 0 < 1-(p-b)/p := sub_pos.mpr ((div_lt_one hp').mpr (by linarith))
  have e : Function.Periodic f 1 := fun t => by unfold f; rw [mul_add,mul_one,ht.period]
  have hd : ∀ t, ∃ d ∈ Icc (-(2*π*(p-b))) (2*π*b), HasDerivWithinAt f d (Ici t) t := by
    intro t
    obtain ⟨d,hd,hv⟩ := ht.deriv (2*π*t)
    have he : HasDerivWithinAt (fun y : ℝ => 2*π*y) (2*π) (Ici t) t := by
      simpa using (((hasDerivAt_id' t).const_mul (2*π)).hasDerivWithinAt (s := Ici t))
    have he' : MapsTo (fun y : ℝ => 2*π*y) (Ici t) (Ici (2*π*t)) :=
      fun _ h => mul_le_mul_of_nonneg_left h (by positivity)
    refine ⟨d*(2*π),⟨?_,?_⟩,hv.comp t he he'⟩
    · linarith only [mul_le_mul_of_nonneg_left hd.1 (by positivity : (0:ℝ) ≤ 2*π)]
    · linarith only [mul_le_mul_of_nonneg_left hd.2 (by positivity : (0:ℝ) ≤ 2*π)]
  refine variance (ht.cont.comp (continuous_const.mul continuous_id')) e hd
    (by positivity) (by positivity) (by positivity) ?_
  field_simp
  ring

end HeunSpectralTrees.Velocity
