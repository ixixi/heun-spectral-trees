module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The averages on a circular arc and its complement.

Pair points at the same fraction of the two intervals, measured in opposite
directions. A triangular upper bound of area one controls the difference
of the two averages.
-/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase
open intervalIntegral

theorem tent {h : ℝ → ℝ} {d : ℝ} (hc : Continuous h) (hd : 0 < d) (hd' : d < 1)
    (hl : ∀ t ∈ Set.Icc (0:ℝ) 1, h t*d ≤ 2*t)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, h t*(1-d) ≤ 2-2*t) :
    (∫ t in (0:ℝ)..1, h t) ≤ 1 := by
  have low : (∫ t in (0:ℝ)..d, h t) ≤ d := by
    apply (mul_le_mul_iff_left₀ hd).mp
    rw [← integral_mul_const]
    have he : (∫ t in (0:ℝ)..d, 2*t) = d*d := by
      rw [integral_const_mul,integral_id]
      ring
    exact (integral_mono_on hd.le ((hc.mul continuous_const).intervalIntegrable ..)
      ((continuous_const.mul continuous_id').intervalIntegrable ..)
      (fun t ht => hl t ⟨ht.1, ht.2.trans hd'.le⟩)).trans_eq he
  have high : (∫ t in d..(1:ℝ), h t) ≤ 1-d := by
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr hd')).mp
    rw [← integral_mul_const]
    have he : (∫ t in d..(1:ℝ), 2-2*t) = (1-d)*(1-d) := by
      rw [integral_sub (f := fun _ : ℝ => (2:ℝ)) (g := fun t : ℝ => 2*t) intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) ..),
        integral_const,integral_const_mul,integral_id,smul_eq_mul]
      ring
    exact (integral_mono_on hd'.le ((hc.mul continuous_const).intervalIntegrable ..)
      ((continuous_const.sub (continuous_const.mul continuous_id')).intervalIntegrable ..)
      (fun t ht => hr t ⟨hd.le.trans ht.1,ht.2⟩)).trans_eq he
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 d) (hc.intervalIntegrable d 1)]
  linarith

/-- The slope inequalities of a periodic, normalized velocity. -/
structure Slopes (f : ℝ → ℝ) (u : ℝ) : Prop where
  cont : Continuous f
  period : Function.Periodic f 1
  pos : 0 < u
  lt : u < 1
  inc : ∀ x y, x ≤ y → (f y-f x)*(1-u) ≤ 2*(y-x)
  dec : ∀ x y, x ≤ y → (f x-f y)*u ≤ 2*(y-x)

def arcMean (f : ℝ → ℝ) (a s : ℝ) : ℝ := ∫ t in (0:ℝ)..1, f (a+s*t)

theorem arc_sub {f : ℝ → ℝ} {u : ℝ} (hf : Slopes f u) (a s : ℝ) :
    arcMean f a s - arcMean f a (s-1) ≤ 1 := by
  have hc (w : ℝ) : Continuous (fun t => f (a+w*t)) :=
    hf.cont.comp (continuous_const.add (continuous_const.mul continuous_id'))
  unfold arcMean
  rw [← integral_sub ((hc s).intervalIntegrable ..) ((hc (s-1)).intervalIntegrable ..)]
  refine tent ((hc s).sub (hc (s-1))) (sub_pos.mpr hf.lt) (by linarith [hf.pos]) ?_ ?_
  · intro t ht
    have h := hf.inc (a+(s-1)*t) (a+s*t) (by linarith [ht.1])
    linarith
  · intro t ht
    have h := hf.dec (a+s*t) (a+(s-1)*t+1) (by linarith [ht.2])
    rw [hf.period] at h
    linarith

theorem arc_abs_sub {f : ℝ → ℝ} {u : ℝ} (hf : Slopes f u) (a s : ℝ) :
    |arcMean f a s - arcMean f a (s-1)| ≤ 1 := by
  have hn : Slopes (fun t => -f t) (1-u) := by
    refine ⟨hf.cont.neg, fun x => by rw [hf.period], sub_pos.mpr hf.lt,
      by linarith [hf.pos],?_,?_⟩
    · intro x y h
      linarith [hf.dec x y h]
    · intro x y h
      linarith [hf.inc x y h]
  have h := arc_sub hn a s
  simp only [arcMean,integral_neg] at h
  refine abs_le.mpr ⟨?_,arc_sub hf a s⟩
  unfold arcMean
  linarith

theorem arc_scale (f : ℝ → ℝ) (a s : ℝ) :
    s * arcMean f a s = ∫ x in a..a+s, f x := by
  simp [arcMean]

theorem arc_mean {f : ℝ → ℝ} {u : ℝ} (hf : Slopes f u)
    (hm : (∫ t in (0:ℝ)..1, f t) = 0) (a s : ℝ) :
    |arcMean f a s| ≤ |1-s| := by
  have h0 := hf.period.intervalIntegral_add_eq (a+(s-1)) 0
  rw [show a+(s-1)+1 = a+s by ring,zero_add,hm] at h0
  have h : (s-1) * arcMean f a (s-1) = s * arcMean f a s := by
    rw [arc_scale,arc_scale,← integral_add_adjacent_intervals
      (hf.cont.intervalIntegrable a (a+(s-1))) (hf.cont.intervalIntegrable (a+(s-1)) (a+s)),h0,add_zero]
  calc
    _ = |(1-s)*(arcMean f a s-arcMean f a (s-1))| := by congr 1; linarith
    _ ≤ _ := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (arc_abs_sub hf a s)

theorem arc {f : ℝ → ℝ} {u : ℝ} (hf : Slopes f u)
    (hm : (∫ t in (0:ℝ)..1, f t) = 0) (a : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |∫ t in a..a+s, f t| ≤ s*(1-s) := by
  rw [← arc_scale, abs_mul, abs_of_nonneg hs.1]
  have h := arc_mean hf hm a s
  rw [abs_of_nonneg (sub_nonneg.mpr hs.2)] at h
  exact mul_le_mul_of_nonneg_left h hs.1

theorem pointwise {f : ℝ → ℝ} {u : ℝ} (hf : Slopes f u)
    (hm : (∫ t in (0:ℝ)..1, f t) = 0) (a : ℝ) : |f a| ≤ 1 := by
  simpa [arcMean] using arc_mean hf hm a 0

end HeunSpectralTrees.Phase
