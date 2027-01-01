module

public import HeunSpectralTrees.Finite.Low

@[expose] public section

namespace HeunSpectralTrees.Finite.Low

theorem nodup_orders (k : ℕ) : (orders k).Nodup := by
  have h (m : ℕ) : (List.range m).permutations'.Nodup :=
    (List.permutations_perm_permutations' _).nodup_iff.mp
      (List.nodup_permutations _ List.nodup_range)
  apply List.nodup_flatMap.mpr
  constructor
  · intro m _
    apply List.nodup_flatMap.mpr
    constructor
    · intro p _
      exact (h _).map (by intro a b he; exact (Order.mk.inj he).2.2)
    · apply List.Pairwise.imp _ (h m)
      intro a b hab x h1 h2
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨v, _, hv⟩ := List.mem_map.mp h2
      exact hab (Order.mk.inj hv).2.1.symm
  · apply List.Pairwise.imp _ (List.nodup_range' (s := 1) (n := k))
    intro a b hab x h1 h2
    obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp h1
    obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨_, _, hx⟩ := List.mem_map.mp h2
    exact hab (Order.mk.inj hx).1.symm

theorem nodup_moves (k : ℕ) : (moves k).Nodup := by
  by_cases h : k = 4
  · subst k; decide
  · simp [moves,h]

theorem order_count : (orders 3).length = 16 ∧ (orders 4).length = 72 := by
  decide +kernel

theorem audit_append (k : ℕ) (a b : List Order) :
    audit k (a ++ b) = sumReports (audit k a) (audit k b) := by
  induction a with
  | nil => simp [audit, sumReports, empty]
  | cons x xs ih =>
    change sumReports _ (audit k (xs ++ b)) =
      sumReports (sumReports _ (audit k xs)) _
    rw [ih]
    simp [sumReports, Nat.add_assoc, Bool.and_assoc]

theorem audit_split (k n : ℕ) (a : List Order) :
    audit k a = sumReports (audit k (a.take n)) (audit k (a.drop n)) := by
  rw [← audit_append, List.take_append_drop]

theorem audit_strict {k : ℕ} {os : List Order} (h : (audit k os).strict = true)
    {o : Order} (ho : o ∈ os) {s : List Ordering} (hs : s ∈ forms k o) :
    Ordering.gt ∈ s ∧ Ordering.lt ∉ s := by
  have h' : (checkForms (forms k o)).strict = true := by
    clear hs
    induction os with
    | nil => simp at ho
    | cons x xs ih =>
      change (_ && (audit k xs).strict) = true at h
      obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp ho with rfl|ht'
      · exact hx
      · exact ih ht ht'
  clear ho h
  generalize forms k o = l at hs h'
  induction l with
  | nil => simp at hs
  | cons x xs ih =>
    change ((report x).strict && (checkForms xs).strict) = true at h'
    obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp h'
    rcases List.mem_cons.mp hs with rfl|ht'
    · simpa [report] using hx
    · exact ih ht' ht

theorem mem_signs {k : ℕ} {v w : Row} {s : Ordering} :
    s ∈ signs k v w ↔ ∃ j < k, ∃ l < k, sign (H k v w j l) = s := by
  simp [signs]

theorem form_strict {k : ℕ} (ht : (audit k (orders k)).strict = true)
    {o : Order} (ho : o.Legal k) {op : Move} (hop : op.Legal k)
    {i : ℕ} (hi : i < k+1) :
    let v := act k (radial k o) op
    let M := H k (v i) (v (adjacent k i))
    (∀ j < k, ∀ l < k, sign (M j l) ≠ .lt) ∧
      (∃ j < k, ∃ l < k, sign (M j l) = .gt) := by
  let v := act k (radial k o) op
  have hs : signs k (v i) (v (adjacent k i)) ∈ forms k o :=
    List.mem_flatMap.mpr ⟨op,mem_moves.mpr hop,
      List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩
  obtain ⟨hs₁,hs₂⟩ := audit_strict ht (mem_orders.mpr ho) hs
  exact ⟨fun j hj l hl he => hs₂ (mem_signs.mpr ⟨j,hj,l,hl,he⟩), mem_signs.mp hs₁⟩

end HeunSpectralTrees.Finite.Low
