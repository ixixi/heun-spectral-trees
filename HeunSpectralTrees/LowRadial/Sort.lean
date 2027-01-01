module

public import HeunSpectralTrees.LowRadial.Cyclic
public import Mathlib.Data.List.Sort

@[expose] public section

/-! # The legal radius orders associated with a vertex -/

namespace HeunSpectralTrees.LowRadial
open HeunSpectralTrees.Finite.Low
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ}

theorem increasing_permutation (n : ℕ) (f : ℕ → ℝ)
    (h : ∀ i < n, ∀ j < n, f i = f j → i = j) :
    ∃ xs : List ℕ, xs.Perm (List.range n) ∧ xs.Pairwise (fun i j => f i < f j) := by
  let r : ℕ → ℕ → Prop := fun i j => f i ≤ f j
  let : Std.Total r := ⟨fun i j => le_total (f i) (f j)⟩
  let : IsTrans ℕ r := ⟨fun _ _ _ h h' => le_trans h h'⟩
  have hp := List.perm_insertionSort r (List.range n)
  have hd := hp.nodup_iff.mpr List.nodup_range
  refine ⟨_,hp,?_⟩
  apply ((List.pairwise_insertionSort r _).and hd).imp_of_mem
  intro i j hi hj hij
  exact lt_of_le_of_ne hij.1 fun e => hij.2 <| h i (List.mem_range.mp (hp.mem_iff.mp hi))
    j (List.mem_range.mp (hp.mem_iff.mp hj)) e

def radius (Q : Fin (k+1) → ℂ) (s : Fin (k+1)) (a i : ℕ) :=
  Real.exp (Q (s+Fin.ofNat (k+1) (a+i))).re

def InOrder (Q : Fin (k+1) → ℂ) (s : Fin (k+1)) (o : Order) :=
  o.plus.Pairwise (fun i j => radius Q s 0 i < radius Q s 0 j) ∧
  o.minus.Pairwise (fun i j => radius Q s o.m i < radius Q s o.m j)

theorem rays_order (hQ : Good Q) {s : Fin (k+1)} {m : ℕ} {b : ℂ}
    (hm : 1 ≤ m) (hm' : m ≤ k) (h : Rays Q s m b) :
    ∃ o : Order, o.m = m ∧ o.Legal k ∧ InOrder Q s o := by
  have hs : ∀ a n : ℕ, a+n ≤ k+1 → (a+n ≤ m ∨ m ≤ a) →
      ∀ i < n, ∀ j < n, radius Q s a i = radius Q s a j → i = j := by
    intro a n han hmn i hi j hj he
    have hi' : (Fin.ofNat (k+1) (a+i) : Fin (k+1)).val = a+i := by
      rw [Fin.val_ofNat,Nat.mod_eq_of_lt (by omega)]
    have hj' : (Fin.ofNat (k+1) (a+j) : Fin (k+1)).val = a+j := by
      rw [Fin.val_ofNat,Nat.mod_eq_of_lt (by omega)]
    have hr := radii_distinct hQ h (p := Fin.ofNat (k+1) (a+i)) (q := Fin.ofNat (k+1) (a+j)) (by omega)
      (Real.exp_injective he)
    rw [hr,hj'] at hi'
    omega
  obtain ⟨p,hp,hp'⟩ := increasing_permutation m _ (hs 0 m (by omega) (by omega))
  obtain ⟨n,hn,hn'⟩ := increasing_permutation (k+1-m) _ (hs m (k+1-m) (by omega) (by omega))
  exact ⟨⟨m,p,n⟩,rfl,⟨hm,hm',hp,hn⟩,hp',hn'⟩

end
end HeunSpectralTrees.LowRadial
