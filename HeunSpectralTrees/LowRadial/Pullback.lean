module

public import HeunSpectralTrees.LowRadial.Jumps
public import HeunSpectralTrees.LowRadial.Scale
public import HeunSpectralTrees.LowRadial.AxisWeights

@[expose] public section

/-! # From the pulled-back line integrals to the successive segment sums -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology MeasureTheory HeunSpectralTrees.Finite.Low
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {s p : Fin (k+1)} {o : Order} {b : ℂ} {m : ℕ}

theorem scale_integral {r : ℝ} (hr : 0 < r) (f : ℝ → ℂ) :
    (r:ℂ) * (∫ t in Ioo (0:ℝ) 1, f (t*r)) = ∫ y in Ioo (0:ℝ) r, f y := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one,
    ← Complex.real_smul,intervalIntegral.smul_integral_comp_mul_right,
    zero_mul,one_mul,intervalIntegral.integral_of_le hr.le,integral_Ioc_eq_integral_Ioo]

theorem pull_formula (hQ : Good Q) (hm : 1 ≤ m) (hm' : m ≤ k) (hb : ‖b‖ = 1)
    (hr : Rays Q s m b) (p : Fin (k+1)) (f : ℝ → ℂ)
    (hf : ∀ t ∈ Ioo (0:ℝ) 1, phase k (startIndex m p + netJump (lineX Q s m) p t) *
      axisDensity (lineX Q s m) (t*lineX Q s m p) = f (t*modulus Q s p)) :
    periods Q (s+p) = scale Q s * ∫ y in Ioo (0:ℝ) (modulus Q s p), f y := by
  rw [periods,radial_scaled hQ hm hm' hr,← scale_integral (show 0 < modulus Q s p from
      Real.exp_pos _) f,mul_assoc,mul_assoc]
  congr 1
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro t ht
  dsimp only
  rw [← hf t ht,pulled_kernel hQ hm hm' hb hr _ ht,phase_add]
  ring

theorem plus_formula (hQ : Good Q) (ho : o.Legal k) (hs : InOrder Q s o)
    (hb : ‖b‖ = 1) (hr : Rays Q s o.m b) (ha : AxisData (lineX Q s o.m))
    (hp : p.val < o.m) : periods Q (s+p) =
      scale Q s * actualPeriods k o (positiveWeights Q s o) (negativeWeights Q s o) p.val := by
  have hj := ho.2.2.1.mem_iff.mpr (List.mem_range.mpr hp)
  have he : radius Q s 0 p.val = modulus Q s p := by
    change modulus Q s (label k 0 p.val) = _
    rw [show label k 0 p.val = p by apply Fin.ext;rw [label_val (by omega),zero_add]]
  rw [actualPeriods,ite_eq_left hp,positiveWeights,← radial_segments (increasing_plus hs) ha.1 k hj,
    he]
  apply pull_formula hQ ho.1 ho.2.1 hb hr
  intro t ht
  rw [startIndex,ite_eq_left hp,positive_jumps ho Q s hp ht,trace,
    show lineX Q s o.m p = modulus Q s p from ite_eq_left hp]

theorem minus_formula (hQ : Good Q) (ho : o.Legal k) (hs : InOrder Q s o)
    (hb : ‖b‖ = 1) (hr : Rays Q s o.m b) (ha : AxisData (lineX Q s o.m))
    (hp : ¬p.val < o.m) : periods Q (s+p) =
      scale Q s * actualPeriods k o (positiveWeights Q s o) (negativeWeights Q s o) p.val := by
  have hj := ho.2.2.2.mem_iff.mpr (List.mem_range.mpr
    (show p.val-o.m < k+1-o.m by omega))
  have he : radius Q s o.m (p.val-o.m) = modulus Q s p := by
    change modulus Q s (label k o.m (p.val-o.m)) = _
    rw [show label k o.m (p.val-o.m) = p by apply Fin.ext;rw [label_val (by omega)];omega]
  rw [actualPeriods,ite_eq_right hp,negativeWeights,← radial_segments (increasing_minus hs)
    (axis_neg_integrable ha) k hj,he]
  apply pull_formula hQ ho.1 ho.2.1 hb hr
  intro t ht
  rw [startIndex,ite_eq_right hp,negative_jumps ho Q s hp ht,trace,
    show lineX Q s o.m p = -modulus Q s p from ite_eq_right hp,mul_neg]

end
end HeunSpectralTrees.LowRadial
