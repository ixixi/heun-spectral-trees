module

public import HeunSpectralTrees.Finite.LowExchangeValues

@[expose] public section

/-! # Prescribed moments in the reflected or unreflected frame -/

namespace HeunSpectralTrees.Finite.Low.Five

open LowRadial LowContact LowContact.Motion LowContact.Motion.Broken Set Complex
open scoped Real ComplexConjugate

noncomputable section

variable {b : Bool} {i : Label} {q : ListOfLogs}

theorem prescribed_values (hg : Good q) (hp : Prescribed (some (b,i)) q) :
    let V := value b i q
    ∃ (C : ℂ) (a r m n z : ℝ), C ≠ 0 ∧ 0 < a ∧ 0 < r ∧ 0 < m ∧ 0 < n ∧ 0 < z ∧
      V 3 = C*a ∧ V 2 = C*(r+(1+I)*a) ∧ V 1 = -I*C*m ∧ V 0 = -(C*n) ∧ V 4 = -(C*z) := by
  obtain ⟨c,hc,hd⟩ := hp
  let U := Acts 4 (some (b,i)) (radialVector q 0)
  let f := multiplier b i q 2
  let C := view b c / f
  have hf : f ≠ 0 := multiplier_ne b i q 2
  have hl (j : Label) : ∃ a : ℝ, 0 < a ∧ view b (U (index b i j)) = f * (C*a) := by
    obtain ⟨a,ha,he⟩ := hd (index b i j)
    refine ⟨a,ha,?_⟩
    unfold U C
    rw [he,map_mul,view_real,← mul_assoc,mul_div_cancel₀ _ hf]
  obtain ⟨a,ha,e₃⟩ := hl 2
  obtain ⟨r,hr,e₂⟩ := hl 3
  obtain ⟨m,hm,e₁⟩ := hl 1
  obtain ⟨n,hn,e₀⟩ := hl 0
  obtain ⟨z,hz,e₄⟩ := hl 4
  have hh := multipliers b i q
  obtain ⟨h₀,h₁,h₃,h₄⟩ := hh
  obtain ⟨hs,ht⟩ := switched b i (radialVector q 0)
  unfold U at e₀ e₁ e₂ e₃ e₄
  rw [hs,value_scaled hg,h₃,← mul_assoc,← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul] at e₃
  have hA : value b i q 3 = C*a := mul_left_cancel₀ hf e₃
  rw [ht,value_scaled hg,value_scaled hg,h₃,hA] at e₂
  rw [straight hg 1 (by simp),h₁] at e₁
  rw [straight hg 0 (by simp),h₀,neg_mul] at e₀
  rw [straight hg 4 (by simp),h₄,neg_mul] at e₄
  refine ⟨C,a,r,m,n,z,div_ne_zero ((map_ne_zero (view b)).mpr hc) hf,ha,hr,hm,hn,hz,
    hA,mul_left_cancel₀ hf ?_,mul_left_cancel₀ (mul_ne_zero I_ne_zero hf) ?_,
    mul_left_cancel₀ hf ?_,mul_left_cancel₀ hf ?_⟩
  · unfold f at *
    linear_combination e₂ - multiplier b i q 2*C*a*I_sq
  · rw [e₁]
    linear_combination f*C*m*I_sq
  · rw [mul_neg,← e₀,neg_neg]
  · rw [mul_neg,← e₄,neg_neg]

end
end HeunSpectralTrees.Finite.Low.Five
