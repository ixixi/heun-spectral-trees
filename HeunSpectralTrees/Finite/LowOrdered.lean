module

public import HeunSpectralTrees.Finite.LowTransit

@[expose] public section

/-! # A shared direction in an ordered list forces an adjacent tie -/

namespace HeunSpectralTrees.Finite.Low

open LowRadial LowContact.Motion.Broken Complex Set
open scoped Real

noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ}

theorem strict_lifts (hb : ∀ r, 0 < LowRadial.gap Q r) : StrictMono (fun r => (Q r).im) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro r
  have h := hb r.castSucc
  have he : r.castSucc+1 = r.succ := by
    apply Fin.ext
    rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last _)]
    rfl
  unfold LowRadial.gap at h
  rw [ite_eq_right (Fin.castSucc_lt_last _).ne,add_zero,he] at h
  exact sub_pos.mp h

theorem strict_apart (hb : ∀ r, 0 < LowRadial.gap Q r) : ¬ ContactAt (tips Q) := by
  rintro ⟨i,j,hij,h⟩
  obtain ⟨r,hr,he⟩ := (direction_iff (tips_ne Q j)).mp h
  have hc := strict_lifts hb
  have hz := hb (Fin.last k)
  rw [LowRadial.gap,Fin.last_add_one,ite_eq_left rfl] at hz
  let z : ℂ := (↑((Q (Fin.last k)).im - π) : ℂ)*I
  have h₁ (l) : -π < (Q l-z).im ∧ (Q l-z).im ≤ π := by
    simp only [z,sub_im,mul_I_im,ofReal_re]
    have hl : (Q 0).im ≤ (Q l).im := hc.monotone (Fin.zero_le l)
    have hu : (Q l).im ≤ (Q (Fin.last k)).im := hc.monotone l.le_last
    constructor <;> linarith [Real.pi_pos]
  have h₂ : exp (Q i-z) = exp ((Real.log r : ℂ)+(Q j-z)) := by
    unfold tips at he
    rw [exp_add,← ofReal_exp,Real.exp_log hr,exp_sub,exp_sub,he,mul_div_assoc]
  have h₃ := exp_inj_of_neg_pi_lt_of_le_pi (h₁ i).1 (h₁ i).2
    (by simpa using (h₁ j).1) (by simpa using (h₁ j).2) h₂
  have h₄ := congrArg Complex.im h₃
  simp only [sub_im,add_im,ofReal_im,zero_add,sub_left_inj] at h₄
  exact hij (hc.injective h₄)

theorem contact_swapped (hc : ContactAt (tips Q)) (i : Fin (k+1)) :
    ContactAt (tips (swapLog Q i)) := by
  obtain ⟨a,b,hn,h⟩ := hc
  let σ := Equiv.swap i (i+1)
  refine ⟨σ.symm a,σ.symm b,σ.symm.injective.ne hn,?_⟩
  simpa only [tips,swapLog_exp,show Equiv.swap i (i+1) = σ from rfl,Equiv.apply_symm_apply]
    using h

end
end HeunSpectralTrees.Finite.Low
