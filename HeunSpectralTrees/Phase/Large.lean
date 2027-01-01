module

public import HeunSpectralTrees.Phase.LargeCap

@[expose] public section

/-! The extra order-five comparison on the terminal levels of mass at least one. -/

namespace HeunSpectralTrees.Phase
open HeunSpectralTrees.Finite.High Cells

variable (x : Sectors 5) (j l : Fin 6) (t : ℝ)

theorem large_ordered {w z X Y Z : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hR : 1 ≤ x.mass.R t) (ht : Slabs (width x j t) (width x l t) X Y Z)
    (hba : width x l t ≤ width x j t) (hs : width x j t + width x l t ≤ 1/2) :
    pair (width x j t) (width x l t) X Y Z
      (x.weightedTail j w t/x.mass.R t) (x.weightedTail l z t/x.mass.R t) ≤ 818/1000 := by
  have ha := width_pos x j t
  have hb := width_pos x l t
  have ha' : width x j t ≤ 1 := by linarith
  obtain ⟨i,hi⟩ := covered ha ha'
  obtain ⟨n,hn⟩ := covered hb (hba.trans ha')
  have hta := log_mass x j t hR hw hi
  have htb := log_mass x l t hR hz hn
  have hd := dual_cell (h := true) hb hba hs hn ht
  rw [show (818:ℝ) = ((818:ℕ):ℝ) by norm_num]
  rcases le_total (x.weightedTail l z t/x.mass.R t) (x.weightedTail j w t/x.mass.R t) with he|he
  · have hy := single hi ha ha' X Y ht.seam ht.right ht.avgRight
    exact (corner_le (ratio_range x l t hz).1 he hta htb ((norm_nonneg _).trans hy) hy hd).trans
      (limit_real log_limit hi.1 hn.1 (ordered hi hn hba))
  · have hy : ‖response (-width x l t) X Z‖ ≤ S n := by
      rw [response_neg,Complex.norm_conj]
      exact single hn hb (hba.trans ha') X Z ht.seam ht.left ht.avgLeft
    unfold pair
    rw [norm_sub_rev]
    unfold contrast at hd
    rw [norm_sub_rev] at hd
    exact (corner_le (ratio_range x j t hw).1 he htb (he.trans htb) ((norm_nonneg _).trans hy)
      hy hd).trans (limit_real log_limit hn.1 hn.1 le_rfl)

theorem large_pair (hjl : j ≠ l) {w z X Y Z : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hR : 1 ≤ x.mass.R t)
    (ht : Slabs (width x j t) (width x l t) X Y Z) :
    pair (width x j t) (width x l t) X Y Z
      (x.weightedTail j w t/x.mass.R t) (x.weightedTail l z t/x.mass.R t) ≤ 818/1000 := by
  rcases le_total ((5:ℕ)*x.p t) 4 with h|h
  · have h' : ((5:ℕ):ℝ)*x.p t ≤ ((16:ℕ):ℝ)/4 := by norm_num at h ⊢; exact h
    have ha := actual_bound check16 (by decide) le_rfl (by decide)
      (width_pos x j t) (width_pos x l t) (width_pair x j hjl t) ht
      (ratio_range x j t hw).1 (ratio_range x l t hz).1
      (weighted_cap x j hw.2 t h') (weighted_cap x l hz.2 t h')
    simpa using ha
  · have hs := width_half x j l t h
    rcases le_total (width x l t) (width x j t) with h₁|h₁
    · exact large_ordered x j l t hw hz hR ht h₁ hs
    · rw [pair_swap]
      rw [add_comm] at hs
      exact large_ordered x l j t hz hw hR ht.swap h₁ hs

end HeunSpectralTrees.Phase
