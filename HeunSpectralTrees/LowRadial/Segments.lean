module

public import HeunSpectralTrees.LowRadial.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! # Evaluating the contour and the radial path by the same interval lengths -/

namespace HeunSpectralTrees.LowRadial
open MeasureTheory Set HeunSpectralTrees.Finite.Low Finset
noncomputable section

variable {k : ℕ} {d : ℕ → ℝ} {u : ℝ → ℝ} {xs : List ℕ} {a : ℝ}

theorem integral_head {z : ℕ} (h : Increasing d a (z::xs)) (k : ℕ) (u : ℝ → ℝ)
    (inc : ℕ → ℤ) (b : ℤ) :
    (∫ t in a..d z, trace k d u inc (z::xs) b t) =
      phase k b * lengths d u a (z::xs) 0 := by
  rw [intervalIntegral.integral_of_le h.cons.1.le,integral_Ioc_eq_integral_Ioo,
    lengths,← integral_complex_ofReal,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ ht => trace_head h _ _ _ _ ht.2.le

theorem contour_segments (h : Increasing d a xs) (hu : Integrable u) (k : ℕ)
    (b c : ℤ) : (∫ t in Ioi a, trace k d u (fun _ => c) xs b t) =
      ∑ j ∈ range (xs.length+1), phase k (b + j*c) * lengths d u a xs j := by
  induction xs generalizing a b with
  | nil => simp [trace,steps,lengths,integral_const_mul,integral_complex_ofReal]
  | cons z zs ih =>
    have hi := trace_integrable hu k d (fun _ => c) (z::zs) b
    rw [← intervalIntegral.integral_interval_add_Ioi (b := d z)
      hi.integrableOn hi.integrableOn,integral_head h]
    have he : (∫ t in Ioi (d z), trace k d u (fun _ => c) (z::zs) b t) =
        ∫ t in Ioi (d z), trace k d u (fun _ => c) zs (b+c) t :=
      setIntegral_congr_fun measurableSet_Ioi fun _ ht => trace_after h _ _ _ _ ht
    rw [he,ih h.cons.2,List.length_cons,sum_range_succ' _ (zs.length+1),add_comm]
    simp only [Nat.cast_zero,zero_mul,add_zero]
    apply congrArg (fun y => y+phase k b*lengths d u a (z::zs) 0)
    refine sum_congr rfl ?_
    intro j _
    rw [lengths,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [show b+c+(j:ℤ)*c = b+(j*c+c) by ring]

def targetStep (j z : ℕ) : ℤ := if z < j then 1 else -1

theorem target_segments (h : Increasing d a xs) (hu : Integrable u) (k : ℕ)
    {j : ℕ} (hj : j ∈ xs) (b : ℤ) (w : ℕ → ℝ) (r : ℕ)
    (hw : ∀ n, w (r+n) = lengths d u a xs n) :
    (∫ t in Ioo a (d j), trace k d u (targetStep j) xs b t) = actualRay k j w xs r b := by
  induction xs generalizing a b r with
  | nil => simp at hj
  | cons z zs ih =>
    have hj' := h.1 j hj
    have hw' : lengths d u a (z::zs) 0 = w r := by simpa using (hw 0).symm
    rw [actualRay,← hw',← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hj'.le]
    by_cases e : z = j
    · subst z
      rw [ite_eq_left rfl,add_zero,integral_head h]
    rw [ite_eq_right e]
    have hz := (List.mem_cons.mp hj).resolve_left (Ne.symm e)
    have ht := h.cons.2.1 _ hz
    have hi := trace_integrable hu k d (targetStep j) (z::zs) b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (a := a) (b := d z))
      (hi.intervalIntegrable (a := d z) (b := d j)),integral_head h,intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo]
    congr 1
    have he : (∫ t in Ioo (d z) (d j), trace k d u (targetStep j) (z::zs) b t) =
        ∫ t in Ioo (d z) (d j), trace k d u (targetStep j) zs (b+targetStep j z) t :=
      setIntegral_congr_fun measurableSet_Ioo fun _ h' => trace_after h _ _ _ _ h'.1
    rw [he,ih h.cons.2 hz _ (r+1) (by
      intro n
      rw [show r+1+n = r+(n+1) by omega,hw,lengths])]
    unfold targetStep
    split_ifs <;> simp [sub_eq_add_neg]

theorem radial_segments (h : Increasing d a xs) (hu : Integrable u) (k : ℕ)
    {j : ℕ} (hj : j ∈ xs) (b : ℤ) :
    (∫ t in Ioo a (d j), trace k d u (targetStep j) xs b t) =
      actualRay k j (lengths d u a xs) xs 0 b :=
  target_segments h hu _ hj b _ _ (fun _ => by rw [zero_add])

end
end HeunSpectralTrees.LowRadial
