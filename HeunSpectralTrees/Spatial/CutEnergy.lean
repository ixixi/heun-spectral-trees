module

public import HeunSpectralTrees.Spatial.Mixture
public import HeunSpectralTrees.Spatial.Separation

@[expose] public section

/-! # Integrating two ordered spikes -/

namespace HeunSpectralTrees.Spatial

open Set MeasureTheory

noncomputable section

variable {d w : ℝ → ℝ} {A t s : ℝ}

theorem scale_spike_integral (w : ℝ → ℝ) (c t : ℝ) :
    (∫ x, (Iic t).indicator (fun u => w u*c) x) = (∫ x in Iic t, w x)*c := by
  rw [integral_indicator measurableSet_Iic,integral_mul_const]

theorem spike_single (d w : ℝ → ℝ) (A t : ℝ) :
    energy w A (spike d t) (fun _ => 0) =
      A*((∫ x in Iic t, w x)/(d t)^2) := by
  have he (x : ℝ) : w x * core A (spike d t x) 0 =
      (Iic t).indicator (fun u => w u*(A/(d t)^2)) x := by
    by_cases h : x ∈ Iic t
    · simp only [core,spike,indicator_of_mem h]
      ring
    · simp [core,spike,indicator_of_notMem h]
  unfold energy
  simp only [he]
  rw [scale_spike_integral]
  ring

theorem spike_double (hw : Integrable w) (A : ℝ) (hst : s ≤ t)
    (ht : 0 < d t) (hs : 0 < d s) :
    energy w A (spike d t) (spike d s) =
      peak A (d s / d t) ((∫ x in Iic t, w x)/(d t)^2) ((∫ x in Iic s, w x)/(d s)^2) := by
  let p := A/(d t)^2
  let q := (A+(pairBound-2*A)*(d s/d t))/(d s)^2
  have he (x : ℝ) :
      w x * core A (spike d t x) (spike d s x) =
      (Iic t).indicator (fun u => w u*p) x + (Iic s).indicator (fun u => w u*q) x := by
    by_cases h : x ∈ Iic s
    · have h' : x ∈ Iic t := (show x ≤ s from h).trans hst
      simp only [core,spike,indicator_of_mem h,indicator_of_mem h',p,q]
      field_simp
      ring
    · by_cases h' : x ∈ Iic t
      · simp only [core,spike,indicator_of_notMem h,indicator_of_mem h',p]
        ring
      · simp [core,spike,indicator_of_notMem h,indicator_of_notMem h']
  unfold energy
  simp only [he]
  rw [integral_add ((hw.mul_const p).indicator measurableSet_Iic)
    ((hw.mul_const q).indicator measurableSet_Iic), scale_spike_integral, scale_spike_integral]
  unfold p q peak
  ring

end
end HeunSpectralTrees.Spatial
