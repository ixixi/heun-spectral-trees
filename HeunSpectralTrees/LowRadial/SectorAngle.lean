module

public import HeunSpectralTrees.LowRadial.Sector

@[expose] public section

/-! # Angular coordinates on a closed sector -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.Finite.Low
open scoped Real
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {m j : Fin (k+1)} {y : ℝ} {z : ℂ}

theorem sector_angle (hQ : Good Q) (m j : Fin (k+1)) :
    (m < j → (Q j).im - 2*π ≤ lo Q m ∧ hi Q m ≤ (Q j).im) ∧
    (¬m < j → (Q j).im ≤ lo Q m ∧ hi Q m ≤ (Q j).im + 2*π) := by
  have h (i j : Fin (k+1)) : (Q i).im ≤ (Q j).im + 2*π :=
    ((lifts_mono hQ.bounds i.le_last).trans (full_turn hQ.bounds)).trans
      (add_le_add_left (lifts_mono hQ.bounds (Fin.zero_le j)) _)
  unfold lo hi
  constructor
  · intro ht
    have hs := ht.trans_le j.le_last
    rw [ite_eq_right hs.ne,add_zero]
    exact ⟨sub_le_iff_le_add.mpr (h _ _),lifts_mono hQ.bounds
      (show m+1 ≤ j by rw [Fin.le_def,Fin.val_add_one_of_lt hs];exact ht)⟩
  · intro ht
    refine ⟨lifts_mono hQ.bounds (not_lt.mp ht),?_⟩
    split_ifs with e
    · subst m
      rw [Fin.last_add_one]
      exact add_le_add_left (lifts_mono hQ.bounds (Fin.zero_le _)) _
    rw [add_zero]
    exact h _ _

theorem bank_bound (hQ : Good Q) (j : Fin (k+1)) (hy : y ∈ sector Q m) :
    |bank Q m j y| ≤ π/2 := by
  obtain ⟨ha,hb⟩ := sector_angle hQ m j
  obtain ⟨hl,hu⟩ := hy
  rw [bank,abs_le]
  split_ifs with e
  · constructor <;> linarith [(ha e).1,(ha e).2]
  · constructor <;> linarith [(hb e).1,(hb e).2]

theorem bank_strict (hQ : Good Q) (j : Fin (k+1)) (hy : y ∈ Ioo (lo Q m) (hi Q m)) :
    |bank Q m j y| < π/2 := by
  obtain ⟨ha,hb⟩ := sector_angle hQ m j
  obtain ⟨hl,hu⟩ := hy
  rw [bank,abs_lt]
  split_ifs with e
  · constructor <;> linarith [(ha e).1,(ha e).2]
  · constructor <;> linarith [(hb e).1,(hb e).2]

theorem sector_ne (hQ : Good Q) (j : Fin (k+1)) (hz : z.im ∈ Ioo (lo Q m) (hi Q m))
    (r : ℝ) : exp (z-Q j) ≠ exp (r:ℂ) := by
  obtain ⟨ha,hb⟩ := sector_angle hQ m j
  obtain ⟨hl,hu⟩ := hz
  by_cases e : m < j
  · apply exp_ne_lift <;> rw [sub_im,ofReal_im] <;> linarith [(ha e).1,(ha e).2]
  · apply Ne.symm
    apply exp_ne_lift <;> rw [sub_im,ofReal_im] <;> linarith [(hb e).1,(hb e).2]

theorem sector_slit (hQ : Good Q) (j : Fin (k+1)) (hz : z.im ∈ Ioo (lo Q m) (hi Q m)) :
    1-exp (z-Q j) ∈ slitPlane := by
  let w := exp (z-Q j)
  change 0 < (1-w).re ∨ (1-w).im ≠ 0
  simp only [sub_re,sub_im,one_im,one_re,zero_sub,neg_ne_zero]
  by_contra! he
  have hr : 0 < w.re := by linarith [he.1]
  have h1 : w = (w.re:ℂ) := by apply Complex.ext <;> simp [he.2]
  apply sector_ne hQ j hz (Real.log w.re)
  rw [← ofReal_exp,Real.exp_log hr]
  exact h1

end
end HeunSpectralTrees.LowRadial
