module

public import HeunSpectralTrees.Finite.LowExchange

@[expose] public section

/-! # The weighted pair after continuation around the nearer tip -/

namespace HeunSpectralTrees.Finite.Low

open scoped ComplexConjugate

noncomputable section

def bypass (k : ℕ) (forward : Bool) (A B : ℂ) :=
  A + (if forward then phase k 2 else (phase k 2)⁻¹)*(B-A)

theorem bypass_reflection (k : ℕ) (A B : ℂ) :
    conj (bypass k true A B) = bypass k false (conj A) (conj B) := by
  simp [bypass,phase_conj,phase_rev]

theorem bypass_reversed (k : ℕ) (A B : ℂ) :
    bypass k false A (bypass k true A B) = B ∧
    bypass k true A (bypass k false A B) = B := by
  simp only [bypass,ite_true,Bool.false_eq_true,ite_false,add_sub_cancel_left]
  rw [inv_mul_cancel_left₀ (phase_ne k 2),mul_inv_cancel_left₀ (phase_ne k 2)]
  simp

def rephase (k : ℕ) (j : ℤ) (A : ℂ) := phase k (-2*j)*A

theorem rephase_next (k : ℕ) (j : ℤ) (A : ℂ) :
    rephase k (j+1) A = (phase k 2)⁻¹*rephase k j A := by
  rw [rephase,rephase,show -2*(j+1) = -2+ -2*j by ring,phase_add,phase_rev,mul_assoc]

theorem rephase_turn {k : ℕ} (hk : 0 < k) (j : ℤ) (A : ℂ) :
    rephase k (j+(k+1:ℤ)) (phase k 2*A) = rephase k j A := by
  rw [rephase,← mul_assoc,← phase_add,show -2*(j+(k+1:ℤ))+2 = -((k:ℤ)+k)+ -2*j by ring,
    phase_add,phase_rev,phase_add,phase_pi hk]
  simp [rephase]

theorem bypass_forward_pair (k : ℕ) (j : ℤ) (A B : ℂ) :
    let v := rephase k j B
    let w := rephase k (j+1) A
    (rephase k j A,rephase k (j+1) (bypass k true A B)) =
      (phase k 2*w,v+(1-phase k 2)*w) := by
  simp only [bypass,ite_true,rephase_next]
  unfold rephase
  have hn := phase_ne k 2
  ext1 <;> field_simp
  ring

theorem bypass_inverse_pair (k : ℕ) (j : ℤ) (A B : ℂ) :
    let v := rephase k j A
    let w := rephase k (j+1) B
    (rephase k j (bypass k false A B),rephase k (j+1) A) =
      ((1-(phase k 2)⁻¹)*v+w,(phase k 2)⁻¹*v) := by
  simp only [bypass,Bool.false_eq_true,ite_false,rephase_next]
  unfold rephase
  ext1 <;> ring

end
end HeunSpectralTrees.Finite.Low
