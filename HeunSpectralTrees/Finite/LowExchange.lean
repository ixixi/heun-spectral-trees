module

public import HeunSpectralTrees.Finite.LowArea
public import HeunSpectralTrees.Finite.LowRays

@[expose] public section

/-! # Change of two adjacent cuts and invariance of the signed area -/

namespace HeunSpectralTrees.Finite.Low

open scoped ComplexConjugate
open Complex

noncomputable section

theorem phase_ne (k : ℕ) (m : ℤ) : phase k m ≠ 0 := Complex.exp_ne_zero _

theorem phase_one (k : ℕ) : phase k 1 = phaseAngle k := by
  simp [phase,phaseAngle]

theorem phase_conj (k : ℕ) (m : ℤ) : conj (phase k m) = phase k (-m) := by
  simp [phase,← Complex.exp_conj]

theorem phase_turn (k : ℕ) :
    phaseAngle k * conj (phase k 2) = conj (phaseAngle k) := by
  rw [← phase_one,phase_conj,phase_conj,← phase_add]
  rfl

theorem cuts_forward_inverse (k : ℕ) (v w : ℂ) :
    let a := phase k 2
    ((1-a⁻¹)*(a*w)+(v+(1-a)*w),a⁻¹*(a*w)) = (v,w) := by
  dsimp
  have h := phase_ne k 2
  ext1 <;> field_simp
  ring

theorem cuts_inverse_forward (k : ℕ) (v w : ℂ) :
    let a := phase k 2
    (a*(a⁻¹*v),(1-a⁻¹)*v+w+(1-a)*(a⁻¹*v)) = (v,w) := by
  dsimp
  have h := phase_ne k 2
  ext1 <;> field_simp
  ring

theorem cuts_sum (a v w : ℂ) :
    a*w + (v+(1-a)*w) = v+w ∧ ((1-a⁻¹)*v+w) + a⁻¹*v = v+w := by
  constructor <;> ring

theorem cuts_halfplane (k : ℕ) (v w : ℂ) :
    (phaseAngle k * conj (phase k 2*w) * (v+(1-phase k 2)*w)).re =
      (phaseAngle k * conj v * w).re := by
  have hm : conj (phaseAngle k) * phase k 2 = phaseAngle k := by
    simpa only [map_mul,starRingEnd_self_apply] using congrArg (starRingEnd ℂ) (phase_turn k)
  rw [map_mul,← mul_assoc,phase_turn]
  have h : conj (phaseAngle k) * conj w * (v+(1-phase k 2)*w) =
      conj (phaseAngle k * conj v * w) +
        (conj (phaseAngle k)-phaseAngle k)*(conj w*w) := by
    rw [map_mul,map_mul,starRingEnd_self_apply]
    linear_combination -(conj w*w)*hm
  rw [h,add_re,conj_re]
  simp only [mul_re,mul_im,sub_re,sub_im,conj_re,conj_im]
  ring

theorem cuts_forward_area (k : ℕ) (v w : ℂ) (xs : List ℂ) :
    area k ((phase k 2*w)::(v+(1-phase k 2)*w)::xs) = area k (v::w::xs) := by
  have h := merge_area k (phase k 2*w) (v+(1-phase k 2)*w) xs
  rw [(cuts_sum _ _ _).1,cuts_halfplane] at h
  linarith [merge_area k v w xs]

theorem cuts_inverse_area (k : ℕ) (v w : ℂ) (xs : List ℂ) :
    area k (((1-(phase k 2)⁻¹)*v+w)::((phase k 2)⁻¹*v)::xs) = area k (v::w::xs) := by
  have h := cuts_forward_area k ((1-(phase k 2)⁻¹)*v+w) ((phase k 2)⁻¹*v) xs
  have h' := Prod.mk.inj (cuts_inverse_forward k v w)
  rw [h'.1,h'.2] at h
  exact h.symm

theorem area_append (k : ℕ) (xs ys : List ℂ) :
    area k (xs++ys) = area k xs + area k ys -
      2 * Real.sin (angle k) * (conj xs.sum * ys.sum).im := by
  induction xs with
  | nil => simp [area]
  | cons x xs ih =>
    rw [List.cons_append,area,area,ih,List.sum_append,List.sum_cons,map_add,mul_add,
      add_mul,add_im,add_im]
    ring

theorem area_cyclic (k : ℕ) (xs ys : List ℂ) (h : (xs++ys).sum = 0) :
    area k (ys++xs) = area k (xs++ys) := by
  rw [List.sum_append] at h
  rw [area_append,area_append,eq_neg_of_add_eq_zero_left h]
  simp only [map_neg,mul_im,neg_re,neg_im,conj_re,conj_im]
  ring

end
end HeunSpectralTrees.Finite.Low
