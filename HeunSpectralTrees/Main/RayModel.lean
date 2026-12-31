module

public import HeunSpectralTrees.Main.RayGreen
public import HeunSpectralTrees.Main.RayCircleOrder
import Mathlib.Tactic.Ring

/-! # The circular and cylindrical solutions of the transport equations -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Set Complex
open scoped Real
variable {k : ℕ} {ι : Type*} {i j : ι} {a : ι → ℝ}

theorem NextAngle.kernel (h : NextAngle a i j) (hk : 1 < k) (m : ι)
    [Decidable (m = j)] :
    boundaryKernel k (coneExponent k * forwardGap a m j) -
      phase (coneExponent k * forwardGap a i j) *
        boundaryKernel k (coneExponent k * forwardGap a m i) =
          if m = j then -I else 0 := by
  unfold boundaryKernel
  rw [← mul_assoc,← phase_add,← mul_add,add_comm (forwardGap a i j)]
  by_cases hm : m = j
  · rw [ite_eq_left hm]
    subst m
    rw [h.turn,show forwardGap a j j = 0 by simp [forwardGap],mul_zero,
      show phase 0 = 1 by simp [phase],one_mul]
    exact kernel_jump hk
  · rw [ite_eq_right hm,h.add m hm,sub_self]

variable [Fintype ι] {c : ι → ℂ}

/-- In a frame oriented along the ray this is the increasing trace of f − i f'. -/
def tipModel (k : ℕ) (a : ι → ℝ) (c : ι → ℂ) (i : ι) : ℂ :=
  ∑ m, c m * boundaryKernel k (coneExponent k * forwardGap a m i)

/-- The common constant in the terminal derivative is immaterial. -/
def endModel (a : ι → ℝ) (c : ι → ℂ) (i : ι) : ℂ :=
  ∑ m, if a m ≤ a i then -I*c m else 0

theorem NextAngle.model (h : NextAngle a i j) (hk : 1 < k) (c : ι → ℂ) :
    tipModel k a c j - phase (coneExponent k * forwardGap a i j) * tipModel k a c i =
      -I*c j := by
  classical
  unfold tipModel
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  have hh (m : ι) :
      c m * boundaryKernel k (coneExponent k * forwardGap a m j) -
        phase (coneExponent k * forwardGap a i j) *
          (c m * boundaryKernel k (coneExponent k * forwardGap a m i)) =
        if m = j then -I*c m else 0 := by
    rw [mul_left_comm (phase _),← mul_sub,h.kernel hk m]
    split <;> ring
  simp only [hh,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem Follows.model (h : Follows a i j) (ha : OrderedAngles a) (c : ι → ℂ) :
    endModel a c j - endModel a c i = -I*c j := by
  classical
  unfold endModel
  rw [← Finset.sum_sub_distrib]
  have hh (m : ι) :
      (if a m ≤ a j then -I*c m else 0) - (if a m ≤ a i then -I*c m else 0) =
        if m = j then -I*c m else 0 := by
    by_cases hm : m = j
    · rw [ite_eq_left hm,hm,ite_eq_right h.lt.not_ge,ite_eq_left le_rfl,sub_zero]
    rw [ite_eq_right hm]
    by_cases hu : a m ≤ a i
    · rw [ite_eq_left hu,ite_eq_left (hu.trans h.lt.le),sub_self]
    have hh' := lt_of_le_of_ne (not_lt.mp (h.between m (not_le.mp hu))) (Ne.symm (ha.inj.ne hm))
    rw [ite_eq_right hu,ite_eq_right hh'.not_ge,sub_self]
  simp only [hh,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end HeunSpectralTrees.Energy
