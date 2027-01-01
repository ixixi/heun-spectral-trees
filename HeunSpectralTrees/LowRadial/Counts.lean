module

public import HeunSpectralTrees.LowRadial.Labels
public import HeunSpectralTrees.LowRadial.Trace

@[expose] public section

/-! # Counting crossings on either side of the real axis -/

namespace HeunSpectralTrees.LowRadial
open MeasureTheory Set Filter Topology HeunSpectralTrees.Finite.Low Finset
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {s : Fin (k+1)} {o : Order}

theorem positive_steps (ho : o.Legal k) (Q : Fin (k+1) → ℂ) (s : Fin (k+1)) (t : ℝ) :
    steps (radius Q s 0) (fun _ => 1) o.plus t =
      (positiveCount (lineX Q s o.m) t : ℤ) := by
  let X := lineX Q s o.m
  let g (r : Fin (k+1)) : ℤ := if 0 < X r ∧ X r < t then 1 else 0
  obtain ⟨_,hm,hp,_⟩ := ho
  have h : ∀ r, ¬ block 0 o.m r → g r = 0 := by
    intro r hr
    have he : ¬r.val < o.m := fun e => hr ⟨Nat.zero_le _,by rwa [zero_add]⟩
    have hn : X r < 0 := by
      rw [show X r = -modulus Q s r from ite_eq_right he]
      exact neg_lt_zero.mpr (Real.exp_pos _)
    exact ite_eq_right (fun hh => (not_lt_of_ge hn.le) hh.1)
  have hs : (positiveCount X t : ℤ) = ∑ r, g r := by
    simp only [g,positiveCount,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [show (positiveCount (lineX Q s o.m) t : ℤ) = _ from hs,sum_block hp (by omega) h,steps]
  refine sum_congr rfl ?_
  intro j hj
  have ht := List.mem_range.mp (hp.mem_iff.mp (List.mem_toFinset.mp hj))
  simp only [g,X,plus_label hm ht,radius_pos,true_and]

theorem negative_steps (ho : o.Legal k) (Q : Fin (k+1) → ℂ) (s : Fin (k+1)) (t : ℝ) :
    steps (radius Q s o.m) (fun _ => -1) o.minus t =
      -(negativeCount (lineX Q s o.m) t : ℤ) := by
  let X := lineX Q s o.m
  let g (r : Fin (k+1)) : ℤ := if X r < 0 ∧ -X r < t then -1 else 0
  obtain ⟨_,hm,_,hn⟩ := ho
  have h : ∀ r, ¬ block o.m (k+1-o.m) r → g r = 0 := by
    intro r hr
    have he : r.val < o.m := lt_of_not_ge fun e => hr ⟨e,by omega⟩
    have hp : 0 < X r := by
      rw [show X r = modulus Q s r from ite_eq_left he]
      exact Real.exp_pos _
    exact ite_eq_right (fun hh => (not_lt_of_ge hp.le) hh.1)
  have hs : -(negativeCount X t : ℤ) = ∑ r, g r := by
    simp only [g,negativeCount,← sum_filter,sum_const,nsmul_eq_mul,mul_neg_one]
  rw [show -(negativeCount (lineX Q s o.m) t : ℤ) = _ from hs,sum_block hn (by omega) h,steps]
  refine sum_congr rfl ?_
  intro j hj
  have ht := List.mem_range.mp (hn.mem_iff.mp (List.mem_toFinset.mp hj))
  simp only [g,X,minus_label ht,neg_lt_zero,radius_pos,true_and,neg_neg]

theorem increasing_plus (h : InOrder Q s o) : Increasing (radius Q s 0) 0 o.plus :=
  ⟨fun _ _ => radius_pos _ _ _ _,h.1⟩

theorem increasing_minus (h : InOrder Q s o) : Increasing (radius Q s o.m) 0 o.minus :=
  ⟨fun _ _ => radius_pos _ _ _ _,h.2⟩

end
end HeunSpectralTrees.LowRadial
