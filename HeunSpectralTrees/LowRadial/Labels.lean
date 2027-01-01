module

public import HeunSpectralTrees.LowRadial.Sort
public import HeunSpectralTrees.LowRadial.Axis

@[expose] public section

/-! # Local angular labels on each of the two rays -/

namespace HeunSpectralTrees.LowRadial
open MeasureTheory Set Filter Topology HeunSpectralTrees.Finite.Low
noncomputable section

variable {k m : ℕ} {Q : Fin (k+1) → ℂ} {s : Fin (k+1)}

def label (k a j : ℕ) := Fin.ofNat (k+1) (a+j)

def block (a n : ℕ) (r : Fin (k+1)) := a ≤ r.val ∧ r.val < a+n

theorem label_val {a j : ℕ} (h : a+j < k+1) : (label k a j).val = a+j := by
  rw [label,Fin.val_ofNat,Nat.mod_eq_of_lt h]

theorem sum_block {xs : List ℕ} {a n : ℕ} (hp : xs.Perm (List.range n))
    (h : a+n ≤ k+1) {g : Fin (k+1) → ℤ}
    (hz : ∀ r, ¬ block a n r → g r = 0) :
    ∑ r, g r = ∑ j ∈ xs.toFinset, g (label k a j) := by
  classical
  have hl (j) (hj : j ∈ xs.toFinset) : j < n :=
    List.mem_range.mp (hp.mem_iff.mp (List.mem_toFinset.mp hj))
  have he : ∑ r, g r = ∑ r ∈ Finset.univ.filter (block a n), g r :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun r hr hr' =>
      hz r (fun e => hr' (Finset.mem_filter.mpr ⟨hr,e⟩))).symm
  rw [he]
  symm
  refine Finset.sum_bij (fun j _ => label k a j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have hj' := hl _ hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      unfold block; rw [label_val (by omega)]; omega⟩
  · intro i hi j hj e
    have hi' := hl _ hi
    have hj' := hl _ hj
    have h' := congrArg Fin.val e
    rw [label_val (by omega),label_val (by omega)] at h'
    omega
  · intro r hr
    obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp hr).2
    refine ⟨r.val-a,List.mem_toFinset.mpr (hp.mem_iff.mpr (List.mem_range.mpr (by omega))),?_⟩
    apply Fin.ext
    rw [label_val (by omega)]
    omega

def modulus (Q : Fin (k+1) → ℂ) (s j : Fin (k+1)) := Real.exp (Q (s+j)).re

def lineX (Q : Fin (k+1) → ℂ) (s : Fin (k+1)) (m : ℕ) (j : Fin (k+1)) :=
  if j.val < m then modulus Q s j else -modulus Q s j

theorem lineX_nonzero (Q : Fin (k+1) → ℂ) (s : Fin (k+1)) (m : ℕ) (j : Fin (k+1)) :
    lineX Q s m j ≠ 0 := by
  unfold lineX modulus
  split_ifs
  · exact (Real.exp_pos _).ne'
  · exact neg_ne_zero.mpr (Real.exp_pos _).ne'

theorem lineX_eq {b : ℂ} (hr : Rays Q s m b) (j : Fin (k+1)) :
    Complex.exp (Q (s+j)) = b * lineX Q s m j := by
  rw [hr j]
  unfold lineX modulus
  split_ifs <;> simp

theorem lineX_inj (hQ : Good Q) {b : ℂ} (hr : Rays Q s m b) :
    Function.Injective (lineX Q s m) := by
  intro i j he
  apply add_left_cancel (a := s)
  apply hQ.distinct
  change Complex.exp _ = Complex.exp _
  rw [lineX_eq hr,lineX_eq hr,he]

theorem radius_pos (Q : Fin (k+1) → ℂ) (s : Fin (k+1)) (a j : ℕ) :
    0 < radius Q s a j := Real.exp_pos _

theorem plus_label {j : ℕ} (hm : m ≤ k) (hj : j < m) :
    lineX Q s m (label k 0 j) = radius Q s 0 j := by
  rw [lineX,ite_eq_left (show (label k 0 j).val < m by rw [label_val (by omega)];omega)]
  rfl

theorem minus_label {j : ℕ} (hj : j < k+1-m) :
    lineX Q s m (label k m j) = -radius Q s m j := by
  rw [lineX,ite_eq_right (show ¬ (label k m j).val < m by rw [label_val (by omega)];omega)]
  rfl

end
end HeunSpectralTrees.LowRadial
