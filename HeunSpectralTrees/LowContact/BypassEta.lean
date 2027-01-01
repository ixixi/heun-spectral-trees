module

public import HeunSpectralTrees.LowContact.ContactSwap
public import HeunSpectralTrees.LowContact.ExchangeEta

@[expose] public section

/-! # Continuation across a contact for the second differential -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i l : Fin (k+1)}

theorem eta_other (hk : 1 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hl : l ≠ i) (hl' : l ≠ i+1) :
    radialEta Q l = radialEta (swapLog Q i) l := by
  simpa using simple_recovery hk hQ h l l 1 (fun n => by rw [one_mul,moment_other hQ h hl hl'])

theorem eta_near (hk : 1 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hr : (Q i).re < (Q (i+1)).re) :
    radialEta Q i = winding i * radialEta (swapLog Q i) (i+1) :=
  simple_recovery hk hQ h i (i+1) (winding i) (moment_near (by omega) hQ h hr)

theorem eta_forward (hk : 1 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hr : (Q i).re < (Q (i+1)).re) :
    winding i * radialEta Q (i+1) =
      bypass k true (radialEta Q i) (radialEta (swapLog Q i) i) := by
  rw [eta_near hk hQ h hr]
  have hv := swap_recovery hk hQ h (i+1) (i+1) i (winding i)
    ((1-phase k 2)*winding i) (phase k 2) (fun n => by
      rw [moment_forward hk hQ h hr,moment_near (by omega) hQ h hr,bypass,ite_eq_left rfl];ring)
  rw [hv,bypass,ite_eq_left rfl]
  ring

theorem eta_reverse (hk : 1 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hr : (Q (i+1)).re < (Q i).re) :
    radialEta (swapLog Q i) i = winding i * radialEta Q (i+1) ∧
    radialEta Q i = bypass k false (radialEta (swapLog Q i) i)
      (winding i * radialEta (swapLog Q i) (i+1)) := by
  have h₀ : 0 < k := by omega
  have ht : LowRadial.gap (swapLog Q i) i = 0 := by rw [gap_flip h₀,h,neg_zero]
  have hr' : (swapLog Q i i).re < (swapLog Q i (i+1)).re := by
    simpa only [swapLog,ite_true,ite_eq_right (next_ne h₀ i),Complex.add_re,Complex.sub_re,
      jump_real,add_zero,sub_zero] using hr
  have he := eta_near hk (good_swap hQ h) ht hr'
  have hh := eta_forward hk (good_swap hQ h) ht hr'
  rw [swapLog_twice h₀] at he hh
  refine ⟨he,?_⟩
  rw [hh,(bypass_reversed k _ _).1]

end Broken
end HeunSpectralTrees.LowContact.Motion
