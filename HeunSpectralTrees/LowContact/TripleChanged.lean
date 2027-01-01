module

public import HeunSpectralTrees.LowContact.TripleSigns

@[expose] public section

/-! # Excluding a triple tie on either orientation of the exchanged side -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {Q : Pole → ℂ} {i : Pole}

theorem impossible_forward {j : Pole} (hQ : Good Q) (hg : ∀ l, LowRadial.gap Q l < π)
    (hp : Prescribed (some (true,j+1+1)) Q)
    (h : LowRadial.gap Q j = 0) (h' : LowRadial.gap Q (j+1) = 0) : False := by
  obtain ⟨P,hy,hx,hb⟩ := three_signs hQ hg h h'
  obtain ⟨z,a,c,ha,hc,h₁,h₂,he⟩ := unchanged hp P
  obtain ⟨m,hm,e₁⟩ := he j
    ((by decide : ∀ j : Pole, j ≠ j+1+1) j)
    ((by decide : ∀ j : Pole, j ≠ j+1+1+1) j)
  obtain ⟨n,hn,e₂⟩ := he (j+1)
    ((by decide : ∀ j : Pole, j+1 ≠ j+1+1) j)
    ((by decide : ∀ j : Pole, j+1 ≠ j+1+1+1) j)
  rw [e₁,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hy
  rw [e₂,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hx
  rw [uncut_true (j+1+1) (radialVector Q 0),add_mul,h₂,mul_assoc,h₁] at hb
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im] at hb
  have hr := (mul_pos_iff_of_pos_left hm).mp hy
  have hi' : z.im < 0 := lt_of_not_ge fun h => hx.not_ge (mul_nonneg hn.le h)
  nlinarith [mul_pos ha hr,mul_pos hc hr,mul_neg_of_pos_of_neg ha hi']

theorem impossible_backward {j : Pole} (hQ : Good Q) (hg : ∀ l, LowRadial.gap Q l < π)
    (hp : Prescribed (some (false,j)) Q)
    (h : LowRadial.gap Q (j+1) = 0) (h' : LowRadial.gap Q (j+1+1) = 0) : False := by
  obtain ⟨P,hb,hx,hy⟩ := three_signs hQ hg h h'
  obtain ⟨z,a,c,ha,hc,h₁,h₂,he⟩ := unchanged hp P
  obtain ⟨m,hm,e₁⟩ := he (j+1+1+1)
    ((by decide : ∀ j : Pole, j+1+1+1 ≠ j) j)
    ((by decide : ∀ j : Pole, j+1+1+1 ≠ j+1) j)
  obtain ⟨n,hn,e₂⟩ := he (j+1+1)
    ((by decide : ∀ j : Pole, j+1+1 ≠ j) j)
    ((by decide : ∀ j : Pole, j+1+1 ≠ j+1) j)
  rw [e₁,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hy
  rw [e₂,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hx
  rw [uncut_false j (radialVector Q 0),add_mul,h₁,mul_assoc,h₂] at hb
  simp only [Complex.add_re,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im] at hb
  have hr : z.re < 0 := lt_of_not_ge fun h => hy.not_ge (mul_nonneg hm.le h)
  have hi' : z.im < 0 := lt_of_not_ge fun h => hx.not_ge (mul_nonneg hn.le h)
  nlinarith [mul_neg_of_pos_of_neg ha hr,mul_neg_of_pos_of_neg hc hr,mul_neg_of_pos_of_neg hc hi']

end Broken
end HeunSpectralTrees.LowContact.Motion
