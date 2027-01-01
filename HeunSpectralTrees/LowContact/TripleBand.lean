module

public import HeunSpectralTrees.LowContact.ThirdContact

@[expose] public section

/-! # Three consecutive ties in a common semicircle -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {Q : Fin (4+1) → ℂ} {i : Fin (4+1)} {t : ℝ}

theorem cyclic_five (f : Fin (4+1) → ℝ) (i : Fin (4+1)) :
    ∑ j, f j = f i + f (i+1) + f (i+1+1) + f (i+1+1+1) + f (i+1+1+1+1) := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) f]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    Equiv.coe_addLeft,add_zero,add_assoc]
  rfl

theorem tied_bound (hQ : Good Q) (h : LowRadial.gap Q i = 0) :
    ∃ l ∈ Icc (-1:ℝ) 0, ∀ t ∈ core, bankAngle Q i (i+1) t ∈ Icc l (l+1) ∧
      bankAngle Q (i+1) i t ∈ Icc l (l+1) := by
  obtain ⟨l,hl⟩ := tied_step (by decide) hQ h
  have hf := tilt_before (by decide) h
  have hb := tilt_after (by decide) h
  have ht : 1/2 ∈ core := by unfold core;constructor <;> norm_num
  have h₁ := bankAngle_neg hQ ht.1 (show 0 ≤ LowRadial.tilt Q i (i+1) by rw [hf];positivity)
  have h₂ := bankAngle_pos hQ ht.1 (show LowRadial.tilt Q (i+1) i ≤ 0 by rw [hb];linarith [pi_pos])
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hl _ ht
  exact ⟨l,⟨by linarith,by linarith⟩,hl⟩

theorem tie_outer (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (h' : LowRadial.gap Q (i+1) = 0) :
    ∃ l ∈ Icc (-1:ℝ) 0, ∀ t ∈ core, bankAngle Q i (i+1+1) t ∈ Icc l (l+1) ∧
      bankAngle Q (i+1+1) i t ∈ Icc l (l+1) := by
  let r := cutRate Q i * cutRate Q (i+1)
  let j := i+1+1
  have hr : 0 < r := mul_pos (rate_pos _ _) (rate_pos _ _)
  have ht : (r:ℂ)*tips Q j = tips Q i := by
    unfold r j
    rw [Complex.ofReal_mul,mul_assoc,rate_tip h',rate_tip h]
  have ha : ∀ i : Fin (4+1), i+1+1 ≠ i ∧ i+1+1 ≠ i+1 := by decide
  have hf : LowRadial.tilt Q i j = π/2 :=
    (tilt_away h (ha i).1 (ha i).2).trans (tilt_before (by decide) h')
  have hb : LowRadial.tilt Q j i = -π/2 := by
    rw [tilt_opposite Q (ha i).1,hf,neg_div]
  rcases le_total r 1 with he|he
  · refine ⟨0,⟨by norm_num,le_rfl⟩,fun t hu => ?_⟩
    have hd := bankAngle_pos hQ hu.1 (show LowRadial.tilt Q j i ≤ 0 by rw [hb];linarith [pi_pos])
    have hz : LowRadial.side Q i j t = ↑(1-t*r) := by
      rw [side_formula,← ht,← mul_assoc,mul_div_cancel_right₀ _ (tips_ne _ _)]
      push_cast; rfl
    have hn := bankAngle_zero hQ (sub_pos.mpr
      ((mul_le_of_le_one_right hu.1.le he).trans_lt hu.2)) hz
    rw [hb,show -2*(-π/2)/π = 1 by rw [div_eq_iff pi_pos.ne'];ring] at hd
    rw [hn,zero_add]
    exact ⟨⟨le_rfl,zero_le_one⟩,hd⟩
  refine ⟨-1,⟨le_rfl,by norm_num⟩,fun t hu => ?_⟩
  have hd := bankAngle_neg hQ hu.1 (show 0 ≤ LowRadial.tilt Q i j by rw [hf];positivity)
  have hz : LowRadial.side Q j i t = ↑(1-t/r) := by
    rw [side_formula,← ht]
    have hm := tips_ne Q j
    push_cast
    field_simp
  have hn := bankAngle_zero hQ (sub_pos.mpr ((div_lt_one hr).mpr (hu.2.trans_le he))) hz
  rw [hf,show -2*(π/2)/π = -1 by rw [div_eq_iff pi_pos.ne'];ring] at hd
  rw [hn,neg_add_cancel]
  exact ⟨hd,⟨by norm_num,le_rfl⟩⟩

end Broken
end HeunSpectralTrees.LowContact.Motion
