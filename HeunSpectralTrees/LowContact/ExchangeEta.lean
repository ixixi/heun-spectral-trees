module

public import HeunSpectralTrees.LowContact.PreservedScale
public import HeunSpectralTrees.LowContact.ThreeMoments

@[expose] public section

/-! # The same two branches for reciprocal periods -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)}

def radialEta (Q : Fin (k+1) → ℂ) (l : Fin (k+1)) := phase k (2*l.val) * periods Q l

theorem swap_recovery (hk : 1 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (a b c : Fin (k+1)) (x y z : ℂ)
    (he : ∀ n, x*radialMoment Q a n =
      y*radialMoment (swapLog Q i) b n + z*radialMoment (swapLog Q i) c n) :
    x*radialEta Q a =
      y*radialEta (swapLog Q i) b + z*radialEta (swapLog Q i) c := by
  have hk' : 0 < k := by omega
  have hu := tips_ne Q
  have hp := good_swap hQ h
  have hr := recovered_radial (u := tips Q) hk hQ a (Equiv.refl _) (fun _ => rfl)
  have ht (l : Fin (k+1)) := recovered_radial (u := tips Q) hk hp l (interchange i)
      (fun l => (swapLog_exp Q i l).symm)
  have hh : ∀ n, x*(radialArm hk hQ a).moment n =
      y*(radialArm hk hp b).moment n + z*(radialArm hk hp c).moment n := by
    intro n
    simp only [radial_moment,scalar_swap hk']
    linear_combination scalar Q * he n
  have hf := recover_three hu hr (ht b) (ht c) x y z hh
  simp only [radial_eta,scalar_swap hk'] at hf
  apply mul_left_cancel₀ (scalar_ne Q)
  unfold radialEta
  linear_combination hf

theorem simple_recovery (hk : 1 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (a b : Fin (k+1)) (x : ℂ)
    (he : ∀ n, radialMoment Q a n = x*radialMoment (swapLog Q i) b n) :
    radialEta Q a = x*radialEta (swapLog Q i) b := by
  simpa using swap_recovery hk hQ h a b b 1 x 0 (fun n => by simp [he n])

end Broken
end HeunSpectralTrees.LowContact.Motion
