module

public import HeunSpectralTrees.LowRadial.Product
public import HeunSpectralTrees.LowRadial.Counts
public import HeunSpectralTrees.LowRadial.Segments

@[expose] public section

/-! # Matching the angular rule to the list of crossed labels -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.Finite.Low Finset
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {s p : Fin (k+1)} {t : ℝ} {o : Order}

theorem jump_away {q : Fin (k+1)} {m : ℕ} (h : ¬ ((p.val < m) ↔ (q.val < m)))
    (ht : t ∈ Ioo (0:ℝ) 1) : jump (lineX Q s m) p q t = 0 := by
  unfold jump
  exact ite_eq_right (fun hn => h (jump_same ht hn).2)

theorem positive_jumps (ho : o.Legal k) (Q : Fin (k+1) → ℂ) (s : Fin (k+1))
    (hp : p.val < o.m) (ht : t ∈ Ioo (0:ℝ) 1) :
    netJump (lineX Q s o.m) p t =
      steps (radius Q s 0) (targetStep p.val) o.plus (t*modulus Q s p) := by
  obtain ⟨_,hm,hs,_⟩ := ho
  rw [netJump,sum_block (a := 0) hs (by omega) (g := fun q => jump (lineX Q s o.m) p q t)
    (by
      intro q hq
      apply jump_away _ ht
      exact fun he => hq ⟨Nat.zero_le _,by rw [zero_add];exact he.mp hp⟩),steps]
  refine sum_congr rfl ?_
  intro j hj
  have hj' := List.mem_range.mp (hs.mem_iff.mp (List.mem_toFinset.mp hj))
  have hl : label k 0 j < p ↔ j < p.val := by
    rw [Fin.lt_def,label_val (by omega),zero_add]
  simp only [jump,plus_label hm hj',show lineX Q s o.m p = modulus Q s p from ite_eq_left hp,
    sub_neg,lt_div_iff₀ (radius_pos _ _ _ _),one_mul,targetStep,hl]

theorem negative_jumps (ho : o.Legal k) (Q : Fin (k+1) → ℂ) (s : Fin (k+1))
    (hp : ¬p.val < o.m) (ht : t ∈ Ioo (0:ℝ) 1) :
    netJump (lineX Q s o.m) p t =
      steps (radius Q s o.m) (targetStep (p.val-o.m)) o.minus (t*modulus Q s p) := by
  obtain ⟨_,hm,_,hs⟩ := ho
  rw [netJump,sum_block (a := o.m) hs (by omega) (g := fun q => jump (lineX Q s o.m) p q t)
    (by
      intro q hq
      apply jump_away _ ht
      exact fun he => hq ⟨not_lt.mp (mt he.mpr hp),by omega⟩),steps]
  refine sum_congr rfl ?_
  intro j hj
  have hj' := List.mem_range.mp (hs.mem_iff.mp (List.mem_toFinset.mp hj))
  have hl : label k o.m j < p ↔ j < p.val-o.m := by
    rw [Fin.lt_def,label_val (by omega)];omega
  simp only [jump,minus_label hj',show lineX Q s o.m p = -modulus Q s p from ite_eq_right hp,
    mul_neg,neg_div_neg_eq,sub_neg,lt_div_iff₀ (radius_pos _ _ _ _),
    one_mul,targetStep,hl]

end
end HeunSpectralTrees.LowRadial
