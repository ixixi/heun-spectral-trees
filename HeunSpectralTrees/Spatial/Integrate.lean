module

public import HeunSpectralTrees.Spatial.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Integrating the slope along a whole cell or any terminal subinterval -/

noncomputable section

namespace HeunSpectralTrees.Spatial

open Set MeasureTheory

def coord (s x y w : ℝ) := (s*w-x)/(y-x)

def cubicAt (s x y a b c f w : ℝ) :=
  cube a b c f (1-coord s x y w) (coord s x y w) / s

def majorant (s x y a b c f w : ℝ) :=
  negSlope a b c f (1-coord s x y w) (coord s x y w) / (y-x)

variable {s x y w : ℝ}

theorem coord_spec (hs : 0 < s) (hxy : x < y) (hw : w ∈ Icc (x/s) (y/s)) :
    0 ≤ 1-coord s x y w ∧ 0 ≤ coord s x y w ∧
    lin x y (1-coord s x y w) (coord s x y w) = s*w := by
  have hw₁ := (div_le_iff₀ hs).mp hw.1
  have hw₂ := (le_div_iff₀ hs).mp hw.2
  have h := sub_pos.mpr hxy
  unfold coord lin
  constructor
  · rw [sub_nonneg, div_le_iff₀ h]; linarith
  constructor
  · exact div_nonneg (by linarith) h.le
  · field_simp
    ring

theorem cubic_left (hs : 0 < s) (x y a b c f : ℝ) :
    cubicAt s x y a b c f (x/s) = a/s := by
  simp [cubicAt, cube, coord, mul_div_cancel₀ _ hs.ne']

theorem cubic_right (hs : 0 < s) (hxy : x < y) (a b c f : ℝ) :
    cubicAt s x y a b c f (y/s) = f/s := by
  simp [cubicAt, cube, coord, mul_div_cancel₀ _ hs.ne', (sub_pos.mpr hxy).ne']

theorem neg_cube_deriv (a b c f t : ℝ) :
    HasDerivAt (fun v => -cube a b c f (1-v) v) (negSlope a b c f (1-t) t) t := by
  have h := hasDerivAt_id' t
  have g := h.const_sub 1
  have h₀ := (g.pow 3).const_mul a
  have h₁ := ((g.pow 2).mul h).const_mul b
  have h₂ := (g.mul (h.pow 2)).const_mul c
  have h₃ := (h.pow 3).const_mul f
  convert (((h₀.add h₁).add h₂).add h₃).neg using 1 <;> try rfl
  unfold negSlope quad
  simp only [Pi.pow_apply]
  ring

theorem cubic_deriv (hs : 0 < s) (x y a b c f w : ℝ) :
    HasDerivAt (fun z => -cubicAt s x y a b c f z) (majorant s x y a b c f w) w := by
  have h : HasDerivAt (coord s x y) (s/(y-x)) w := by
    unfold coord
    simpa using ((((hasDerivAt_id' w).const_mul s).sub_const x).div_const (y-x))
  have ht := ((neg_cube_deriv a b c f (coord s x y w)).comp w h).div_const s
  simp only [Function.comp_def, neg_div] at ht
  convert ht using 1 <;> try rfl
  unfold majorant
  rw [eq_div_iff hs.ne']
  ring

theorem majorant_integrable (s x y a b c f l r : ℝ) :
    IntervalIntegrable (majorant s x y a b c f) volume l r := by
  apply Continuous.intervalIntegrable
  unfold majorant negSlope quad coord
  fun_prop

theorem cell_integral (hs : 0 < s) (hxy : x < y) (hw : w ∈ Icc (x/s) (y/s))
    {a b c f : ℝ} {g : ℝ → ℝ} (hi : IntervalIntegrable g volume w (y/s))
    (hl : ∀ t ∈ Icc (x/s) (y/s), g t ≤ majorant s x y a b c f t) :
    (∫ t in w..y/s, g t) + f/s ≤ cubicAt s x y a b c f w := by
  have hi' := majorant_integrable s x y a b c f w (y/s)
  have h₁ := intervalIntegral.integral_mono_on hw.2 hi hi'
    (fun t ht => hl t ⟨hw.1.trans ht.1, ht.2⟩)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => cubic_deriv hs x y a b c f t) hi', cubic_right hs hxy] at h₁
  linarith

end HeunSpectralTrees.Spatial
