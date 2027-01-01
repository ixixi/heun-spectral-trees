module

public import HeunSpectralTrees.Finite.LowEnumeration

@[expose] public section

/-! # Sizes of the angular and radius-order enumerations -/

namespace HeunSpectralTrees.Finite.Low

private theorem constant_sum {α : Type} (l : List α) (n : ℕ) :
    (l.map (fun _ => n)).sum = l.length*n := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem orders_size (k : ℕ) :
    (orders k).length =
      ((List.range' 1 k).map fun m => Nat.factorial m * Nat.factorial (k+1-m)).sum := by
  have hp (n : ℕ) : (List.range n).permutations'.length = Nat.factorial n := by
    rw [← (List.permutations_perm_permutations' _).length_eq, List.length_permutations,
      List.length_range]
  simp only [orders, List.length_flatMap, List.length_map, constant_sum, hp]

theorem moves_size (k : ℕ) :
    (moves k).length = if k = 4 then 1+2*(k+1) else 1 := by
  by_cases hk : k = 4
  · subst k; decide
  · simp [moves, hk]

theorem signs_size (k : ℕ) (v b : Row) : (signs k v b).length = k*k := by
  simp only [signs, List.length_flatMap, List.length_map, constant_sum, List.length_range]

theorem forms_size (k : ℕ) (o : Order) :
    (forms k o).length = (moves k).length*(k+1) := by
  simp only [forms, List.length_flatMap, List.length_map, List.length_range, constant_sum]

theorem form_report_count (l : List (List Ordering)) : (checkForms l).count = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change 1 + (checkForms xs).count = xs.length + 1
    rw [ih, Nat.add_comm]

theorem audit_count (k : ℕ) (os : List Order) :
    (audit k os).count = os.length * ((moves k).length*(k+1)) := by
  induction os with
  | nil => simp [audit,empty]
  | cons x xs ih =>
    change (checkForms (forms k x)).count + (audit k xs).count =
      (xs.length+1) * ((moves k).length*(k+1))
    rw [form_report_count, forms_size, ih, Nat.succ_mul, Nat.add_comm]

end HeunSpectralTrees.Finite.Low

namespace HeunSpectralTrees.Finite.Low

/-- Every sign in the ordered list has multiplicity. The resulting
identity counts repetitions of equal entries, including both orders of
a pair of unequal indices. -/
theorem all_entries_count (k : ℕ) (o : Order) :
    ((forms k o).map List.length).sum = (moves k).length * (k+1) * (k*k) := by
  have h : (forms k o).map List.length = (forms k o).map (fun _ => k*k) := by
    apply List.map_congr_left
    intro s hs
    obtain ⟨op,_,h⟩ := List.mem_flatMap.mp hs
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact signs_size _ _ _
  rw [h, constant_sum, forms_size]

end HeunSpectralTrees.Finite.Low
