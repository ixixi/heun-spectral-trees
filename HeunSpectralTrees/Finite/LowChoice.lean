module

public import HeunSpectralTrees.Finite.LowSide

@[expose] public section

/-! # At a single contact there are exactly two branches to test -/

namespace HeunSpectralTrees.Finite.Low

open Set LowRadial Complex
open scoped Real

noncomputable section

variable {k : ℕ} {X Q : ℝ → Fin (k+1) → ℂ} {u v : ℝ} {i : Fin (k+1)}

theorem Apart.branch (hd : Apart X u v) (hk : 0 < k) (hc : Continuous Q)
    (σ : Equiv.Perm (Fin (k+1))) (he : ∀ t ∈ Icc u v, ∀ i, exp (Q t i) = X t (σ i))
    (hp : ∀ j, j ≠ i → 0 < gap (Q u) j) {s : ℝ} (hs : s ∈ Ioo u v)
    (hi : 0 < gap (Q s) i) : InOrderOn Q u v := by
  apply InOrderOn.mk_of_pos hc (hs.1.trans hs.2)
  intro t ht j
  by_cases hj : j = i
  · subst j
    exact sign_on_interior (gap_continuous hc i) (hd.ne_zero hk σ he i)
      (Ioo_subset_Ico_self hs) hi t ht
  exact sign_on_interior (gap_continuous hc j) (hd.ne_zero hk σ he j)
    (left_mem_Ico.mpr (hs.1.trans hs.2)) (hp j hj) t ht

theorem Apart.choice (hd : Apart X u v) (hk : 0 < k) (hc : Continuous Q)
    (huv : u < v) (σ : Equiv.Perm (Fin (k+1)))
    (he : ∀ t ∈ Icc u v, ∀ i, exp (Q t i) = X t (σ i))
    (hz : gap (Q u) i = 0) (hp : ∀ j, j ≠ i → 0 < gap (Q u) j) :
    InOrderOn Q u v ∨ InOrderOn (fun t => swapLog (Q t) i) u v := by
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr huv
  rcases lt_or_gt_of_ne (hd.ne_zero hk σ he i s hs) with h|h
  · right
    refine hd.branch (i := i) hk (swapLog_continuous hc i) ((Equiv.swap i (i+1)).trans σ)
      (fun t ht j => (swapLog_exp _ _ _).trans (he t ht _)) ?_ hs ?_
    · exact fun j hj => (gap_at_contact hz j).symm ▸ hp j hj
    rw [gap_flip hk]
    exact neg_pos.mpr h
  exact Or.inl (hd.branch hk hc σ he hp hs h)

end
end HeunSpectralTrees.Finite.Low
