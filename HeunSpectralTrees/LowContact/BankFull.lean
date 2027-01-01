module

public import HeunSpectralTrees.LowContact.BankPrincipal
public import HeunSpectralTrees.LowContact.PrescribedPhase
public import HeunSpectralTrees.LowContact.InitialRotation
public import HeunSpectralTrees.LowContact.OffBank

@[expose] public section

/-! # Real lifts of radial directions and the cyclic increment -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)}

def liftedW (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :=
  ((k:ℝ)+1)*((Q i).im/π) + rotationE Q i

def extendedW (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :=
  liftedW Q (i+1) + (if i = Fin.last k then 2*((k:ℝ)+1) else 0)

theorem exp_root_phase (k : ℕ) (z : ℂ) :
    Phase (Complex.exp (z/k)) ((z.im/π)/k) := by
  have he := exp_direction (z/k)
  rw [show z / (k:ℂ) = z * ↑((k:ℝ)⁻¹) by simp [div_eq_mul_inv],
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,
    show z.im * (k:ℝ)⁻¹ / π = z.im / π / k by ring] at he
  simpa only [div_eq_mul_inv,Complex.ofReal_inv,Complex.ofReal_natCast] using he

theorem lifted_phase (hk : 1 < k) (hQ : Good Q) (i : Fin (k+1)) :
    Phase (radialMoment Q i 0) (liftedW Q i/k) := by
  have hp := phase_mul (phase_mul (exp_direction (Q i)) (exp_root_phase k (Q i)))
    (chosen_range hk hQ i).2.1
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast (show 0 < k by omega).ne'
  rw [show Complex.exp (Q i)*Complex.exp (Q i/k) = rayBase Q i from rfl,
    normalizedW,mul_div_cancel₀ _ (rayBase_ne Q i)] at hp
  have e : liftedW Q i/k = (Q i).im/π + (Q i).im/π/k + rotationE Q i/k := by
    unfold liftedW
    field_simp
  rwa [e]

theorem extended_phase (hk : 1 < k) (hQ : Good Q) (i : Fin (k+1)) :
    Phase (winding i * radialMoment Q (i+1) 0) (extendedW Q i/k) := by
  have h := phase_mul (exp_root_phase k (Finite.Low.jump i)) (lifted_phase hk hQ (i+1))
  rw [jump_im] at h
  rw [winding,extendedW]
  by_cases e : i = Fin.last k
  · rw [ite_eq_left e,mul_div_cancel_right₀ _ pi_pos.ne'] at h
    rw [ite_eq_left e,show (liftedW Q (i+1)+2*((k:ℝ)+1))/k =
      2/k + liftedW Q (i+1)/k + 2 by
        have hn : (k:ℝ) ≠ 0 := by exact_mod_cast (show 0 < k by omega).ne'
        field_simp;ring]
    exact h.plus_two
  rw [ite_eq_right e,zero_div,zero_div,zero_add] at h
  rwa [ite_eq_right e,add_zero]

end Broken
end HeunSpectralTrees.LowContact.Motion
