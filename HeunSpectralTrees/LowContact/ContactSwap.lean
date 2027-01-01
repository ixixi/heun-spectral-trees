module

public import HeunSpectralTrees.LowContact.JoinCuts
public import HeunSpectralTrees.LowContact.RawSwap

@[expose] public section

/-! # Adjacent contact formulas for every moment and either ordering -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i l : Fin (k+1)}

theorem moment_other (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hl : l ≠ i) (hl' : l ≠ i+1) (n : ℕ) :
    radialMoment Q l n = radialMoment (swapLog Q i) l n := by
  rw [← raw_integral hQ,← raw_integral (good_swap hQ h)]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ => raw_other h hl hl' n t

theorem moment_near (hk : 0 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hr : (Q i).re < (Q (i+1)).re) (n : ℕ) :
    radialMoment Q i n = winding i * radialMoment (swapLog Q i) (i+1) n := by
  rw [← raw_integral hQ,← raw_integral (good_swap hQ h),← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ ht => raw_near hk hQ h hr n ht

theorem moment_forward (hk : 1 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hr : (Q i).re < (Q (i+1)).re) (n : ℕ) :
    winding i * radialMoment Q (i+1) n =
      bypass k true (radialMoment Q i n) (radialMoment (swapLog Q i) i n) := by
  let f := fun t => winding i * rawCut Q (i+1) n t
  have hi : IntegrableOn f core := Integrable.const_mul (raw_integrable hk hQ _ _) _
  have hg := raw_integrable hk (good_swap hQ h) i n
  have ht : 0 < k := by omega
  have he := cut_change k (rate_inside hr) hi hg
    (fun _ ht' => raw_before ht hQ h n ht'.2) (fun _ ht' => raw_beyond ht h n ht'.1)
  have hh : (∫ t in Ioo (0:ℝ) (cutRate Q i), f t) = ∫ t in core, rawCut Q i n t :=
    cut_scaled (rate_pos _ _) (fun _ ht => prefix_cut hQ h hr n ht)
  rw [hh,raw_integral hQ,raw_integral (good_swap hQ h)] at he
  unfold f at he
  rwa [integral_const_mul,raw_integral hQ] at he

theorem contact_reverse (hk : 1 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hr : (Q (i+1)).re < (Q i).re) (n : ℕ) :
    radialMoment (swapLog Q i) i n = winding i * radialMoment Q (i+1) n ∧
    radialMoment Q i n = bypass k false (radialMoment (swapLog Q i) i n)
      (winding i * radialMoment (swapLog Q i) (i+1) n) := by
  have h₀ : 0 < k := by omega
  have ht : LowRadial.gap (swapLog Q i) i = 0 := by rw [gap_flip h₀,h,neg_zero]
  have hr' : (swapLog Q i i).re < (swapLog Q i (i+1)).re := by
    simpa only [swapLog,ite_true,ite_eq_right (next_ne h₀ i),Complex.add_re,Complex.sub_re,
      jump_real,add_zero,sub_zero] using hr
  have he := moment_near h₀ (good_swap hQ h) ht hr' n
  have hh := moment_forward hk (good_swap hQ h) ht hr' n
  rw [swapLog_twice h₀] at he hh
  refine ⟨he,?_⟩
  rw [hh,(bypass_reversed k _ _).1]

end Broken
end HeunSpectralTrees.LowContact.Motion
