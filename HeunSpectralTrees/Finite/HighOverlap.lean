module

public import HeunSpectralTrees.Finite.HighCoordinates

@[expose] public section

/-! # Uniqueness of the glued value on neighboring closed sectors -/

namespace HeunSpectralTrees.Finite.High

open Real Set Velocity

noncomputable section

variable {k : ℕ} (x : Sectors k) (e : Equiv.Perm (Fin (k+1)))

theorem interval_overlap {w : Fin (k+1) → ℝ} (hw : ∀ i, 0 < w i)
    {i j : Fin (k+1)} (h : i < j) (he : cut w j ≤ cut w i+w i) : j = i+1 := by
  have hi : i.val < j.val := h
  have ho : i.val+1 < k+1 := by omega
  have ha := Fin.val_add_one_of_lt' ho
  by_contra hne
  have hlt : i+1 < j := by
    have hn : j.val ≠ (i+1).val := fun he => hne (Fin.ext he)
    exact Fin.lt_def.mpr (by omega)
  have hlt' : i < i+1 := Fin.lt_def.mpr (by omega)
  exact (not_lt.mpr he) ((cut_le_cut hw hlt').trans_lt
    ((lt_add_of_pos_right _ (hw (i+1))).trans_le (cut_le_cut hw hlt)))

theorem theta_interval (t : ℝ) (i : Fin (k+1)) {φ : ℝ}
    (hφ : φ ∈ Icc (0:ℝ) (2*π/k)) :
    theta x e i φ t ∈ Icc (cut (lengths x e t) i)
      (cut (lengths x e t) i + lengths x e t i) := by
  have hy : (k:ℝ)*φ/(2*π) ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg k) hφ.1) turn_pos.le,?_⟩
    rw [div_le_iff₀ turn_pos,one_mul,mul_comm]
    exact (le_div_iff₀ x.hkR).mp hφ.2
  exact position_mem x e i hy t

theorem theta_range (t : ℝ) (i : Fin (k+1)) {φ : ℝ}
    (hφ : φ ∈ Icc (0:ℝ) (2*π/k)) : theta x e i φ t ∈ Icc (0:ℝ) (2*π) := by
  have h := theta_interval x e t i hφ
  exact ⟨(cut_nonneg (lengths_pos x e t) _).trans h.1,
    h.2.trans ((cut_le_sum (lengths_pos x e t) _).trans_eq (lengths_sum x e t))⟩

theorem theta_injective (i : Fin (k+1)) (t : ℝ) :
    Function.Injective (fun φ => theta x e i φ t) := by
  intro φ ψ he
  have hp := congrArg (fun y => angleInv x e i (t,y)) he
  simpa only [angleInv_theta] using hp

theorem theta_common {i j : Fin (k+1)} (hij : i < j) {t φ ψ : ℝ}
    (hφ : φ ∈ Icc (0:ℝ) (2*π/k)) (hψ : ψ ∈ Icc (0:ℝ) (2*π/k))
    (he : theta x e i φ t = theta x e j ψ t) :
    j = i+1 ∧ φ = 2*π/k ∧ ψ = 0 := by
  have hi := (theta_interval x e t i hφ).2
  have hj := (theta_interval x e t j hψ).1
  have h := cut_le_cut (lengths_pos x e t) hij
  refine ⟨interval_overlap (lengths_pos x e t) hij (hj.trans (he.ge.trans hi)),
    theta_injective x e i t ?_,theta_injective x e j t ?_⟩
  · change theta _ _ _ _ _ = theta _ _ _ _ _
    rw [theta_end]
    exact hi.antisymm (h.trans (hj.trans he.ge))
  · change theta _ _ _ _ _ = theta _ _ _ _ _
    have he' : theta x e j 0 t = cut (lengths x e t) j := by simp [theta,position]
    rw [he']
    exact (he.ge.trans (hi.trans h)).antisymm hj

end
end HeunSpectralTrees.Finite.High
