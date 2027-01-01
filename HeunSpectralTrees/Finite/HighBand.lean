module

public import HeunSpectralTrees.Finite.HighTransport
public import HeunSpectralTrees.Velocity.Jacobian

@[expose] public section

/-! # Angular integrability of the transported field and its derivatives -/

namespace HeunSpectralTrees.Finite.High.Transported

open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l} (u : Transported v)

theorem turn_iff {f : ℝ → ℂ} : IntervalIntegrable f volume 0 1 ↔ Integrable f Velocity.turn :=
  intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one

theorem complex_int {f : ℝ → ℂ}
    (hr : IntervalIntegrable (fun w => (f w).re) volume 0 1)
    (hi : IntervalIntegrable (fun w => (f w).im) volume 0 1) :
    IntervalIntegrable f volume 0 1 := by
  have h := (Velocity.int_angle.mp hr).ofReal.add
    ((Velocity.int_angle.mp hi).ofReal.mul_const Complex.I)
  apply turn_iff.mpr
  exact h.congr (ae_of_all _ fun w => Complex.re_add_im (f w))

theorem angle_int (t : ℝ) :
    IntervalIntegrable (fun w => u.d t (2*π*w)) volume 0 1 :=
  complex_int (Velocity.angleInt u.re t) (Velocity.angleInt u.im t)

theorem time_int (t : ℝ) :
    IntervalIntegrable (fun w => evolve v u.G u.d t (2*π*w)) volume 0 1 :=
  complex_int (Velocity.dmean u.re t).1 (Velocity.dmean u.im t).1

theorem area_int (t : ℝ) :
    IntervalIntegrable (fun w => conj (u.d t (2*π*w))*u.G t (2*π*w)) volume 0 1 := by
  refine IntervalIntegrable.mul_continuousOn ?_
    ((u.cont t).comp (show Continuous (fun w : ℝ => 2*π*w) by fun_prop)).continuousOn
  refine complex_int ?_ ?_
  · simpa only [Complex.conj_re] using Velocity.angleInt u.re t
  · simpa only [Complex.conj_im] using! (Velocity.angleInt u.im t).neg

theorem speed_int (t : ℝ) :
    IntervalIntegrable (fun w => ‖u.d t (2*π*w)‖^2) volume 0 1 := by
  obtain ⟨L,hL⟩ := u.d_bound t
  have hm := ((turn_iff.mp (u.angle_int t)).aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable
  apply Velocity.int_angle.mpr
  refine (integrable_const (L^2)).mono' hm ?_
  filter_upwards [Velocity.mem_turn] with w hw
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hL w hw) _

end
end HeunSpectralTrees.Finite.High.Transported
