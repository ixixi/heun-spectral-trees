module

public import HeunSpectralTrees.Finite.LowFive

@[expose] public section

/-! # Returning to the original labels when the exchanged order terminates -/

namespace HeunSpectralTrees.Finite.Low.Five

open LowRadial LowContact.Motion.Broken Set
open scoped Real

noncomputable section

def Entry : Prop :=
  ∀ (q : ListOfLogs) (i : Label) (b : Bool), Good q → (∀ j, LowRadial.gap q j < π) →
    LowRadial.gap q i = 0 → Nearer b q i → Prescribed none q → (∀ j, j ≠ i → 0 < LowRadial.gap q j) →
      limitSum b i q < 1

def Interior : Prop :=
  ∀ (q : ListOfLogs) (i : Label) (b : Bool), Good q → (∀ j, LowRadial.gap q j < π) →
    0 < LowRadial.gap q i → Prescribed (some (b,i)) q →
    limitSum b i q ≤ 1 → 1 ≤ project b i q →
    limitSum b i q < 1 ∧ 1 < project b i q ∧ ∀ j, 0 < LowRadial.gap q j

theorem boundary {f : ℝ → ℝ} {u v : ℝ} (hc : Continuous f) (huv : u < v)
    (hu : f u < 0) (hn : ∀ t ∈ Ioo u v, f t ≠ 0) : f v ≤ 0 := by
  by_contra! h
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo huv.le hc.continuousOn (show (0:ℝ) ∈ Ioo (f u) (f v) from ⟨hu,h⟩)
  exact hn t ht he

theorem returns_four (start : Entry) (inside : Interior) : Returns 4 := by
  intro _ Q u v i b huv hc hz hn hp hpos ho hg hcv
  let R := fun t => swapLog (Q t) i
  have hR : Continuous R := swapLog_continuous hc i
  let f := fun t => max (limitSum b i (R t)-1) (1-project b i (R t))
  have hf : Continuous f :=
    ((limitSum_cont b i hR).sub continuous_const).max (continuous_const.sub (project_cont b i hR))
  have hu : f u < 0 := by
    obtain ⟨hgu,hq,_⟩ := hg u (left_mem_Icc.mpr huv.le)
    refine max_lt (sub_neg.mpr ?_) (sub_neg.mpr ((nearer_iff b hz).mp hn))
    have hstart := start _ i b (old_good hz hgu) (fun j => by rw [← gap_at_contact hz]; exact hq j)
      hz hn hp hpos
    simpa only [limitSum,width,R,gap_at_contact hz] using hstart
  have hw := boundary hf huv hu (by
    intro t ht he
    obtain ⟨hh,hp',h'⟩ := hg t (Ioo_subset_Icc_self ht)
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp he.le
    obtain ⟨h₃,h₄,_⟩ := inside _ i b hh hp' (ho.pos t ht i) h'
      (sub_nonpos.mp h₁) (sub_nonpos.mp h₂)
    exact he.not_lt (max_lt (sub_neg.mpr h₃) (sub_neg.mpr h₄)))
  obtain ⟨hgv,hqv,hm⟩ := hg v (right_mem_Icc.mpr huv.le)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hw
  have h₃ := sub_nonpos.mp h₂
  rcases (hgv.bounds i).1.eq_or_lt with he|he
  · have hzv : LowRadial.gap (Q v) i = 0 := by
      rw [gap_flip (by decide)] at he
      exact (neg_eq_zero.mp he.symm)
    exact ⟨hzv,nearer_of_weak b hzv hgv h₃⟩
  exact False.elim (strict_apart (inside _ i b hgv hqv he hm (sub_nonpos.mp h₁) h₃).2.2
    (contact_swapped hcv i))

end
end HeunSpectralTrees.Finite.Low.Five
