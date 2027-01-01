module

public import HeunSpectralTrees.Spatial.Difference
public import HeunSpectralTrees.Spatial.MeanBounds

@[expose] public section

/-! # Polarization in the Fourier norm with the two zero modes removed -/

namespace HeunSpectralTrees.Spatial

open Real Set Phase

noncomputable section

/-- Response to exp(-inθ), with lengths in turns. -/
def response (x y a b n : ℝ) : ℂ :=
  (a:ℂ)*wave (-n*(2*π*x)) - (b:ℂ)*wave (n*(2*π*y))

def magnitude (x y a b : ℝ) :=
  pair a b (mean x) (mean y) (distanceSq x y)

def mode (x y a b : ℝ) (n : ℕ) := coeff n *
  (‖response x y a b (-((n:ℝ)+1))‖^2 + ‖response x y a b ((n:ℝ)+2)‖^2)

theorem arc_mode (x n : ℝ) :
    angularMean x (fun θ => Complex.exp (-Complex.I * n * θ)) = wave (-n*(2*π*x)) := by
  unfold angularMean wave
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Complex.ofReal_mul,Complex.ofReal_neg]
  congr 1
  ring

theorem pair_norm (a b : ℝ) (u v : ℂ) :
    ‖(a:ℂ)*u-(b:ℂ)*v‖^2 = pair a b (‖u‖^2) (‖v‖^2) (‖u-v‖^2) := by
  simp only [pair,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  ring

def affine (x y a b L M U : ℝ) :=
  pair a b L M ((x+y)*((L-U)/y + (M-U)/x))

theorem response_sq {x y n : ℝ} (a b : ℝ) (hx : 0 < x) (hy : 0 < y) (hn : n ≠ 0) :
    ‖response x y a b n‖^2 =
      affine x y a b (‖wave (n*(2*π*x))‖^2) (‖wave (n*(2*π*y))‖^2)
        (‖wave (n*(2*π*(x+y)))‖^2) := by
  have h := wave_join_sq (mul_ne_zero (neg_ne_zero.mpr hn)
    (show 2*π ≠ 0 by positivity)) x y
  simp only [mul_assoc,neg_mul,neg_neg,wave_neg_sq] at h
  simp only [response,pair_norm,affine,neg_mul,wave_neg_sq]
  congr 1
  field_simp
  simp only [mul_assoc]
  linarith only [h]

theorem mode_identity {x y : ℝ} (a b : ℝ) (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    mode x y a b n =
    affine x y a b (modeEnergy (2*π*x) n) (modeEnergy (2*π*y) n)
      (modeEnergy (2*π*(x+y)) n) := by
  unfold mode
  rw [response_sq a b hx hy (neg_ne_zero.mpr (by positivity)),response_sq a b hx hy (by positivity)]
  simp only [affine,pair,modeEnergy,neg_mul,wave_neg_sq]
  ring

theorem mode_sum {x y : ℝ} (a b : ℝ) (hx : 0 < x) (hy : 0 < y) (hs : x+y ≤ 1) :
    HasSum (mode x y a b) (magnitude x y a b) := by
  have h₁ := arc_sum (turn_range (x := x) ⟨hx.le,by linarith⟩)
  have h₂ := arc_sum (turn_range (x := y) ⟨hy.le,by linarith⟩)
  have h₃ := arc_sum (turn_range (x := x+y) ⟨(add_pos hx hy).le,hs⟩)
  have h := (((h₁.mul_left a).sub (h₂.mul_left b)).mul_left (a-b)).add
    (((((h₁.sub h₃).div_const y).add ((h₂.sub h₃).div_const x)).mul_left (x+y)).mul_left (a*b))
  simp only [show mode x y a b = (fun n =>
      affine x y a b (modeEnergy (2*π*x) n) (modeEnergy (2*π*y) n)
        (modeEnergy (2*π*(x+y)) n)) from funext (mode_identity a b hx hy)]
  exact h

theorem magnitude_nonneg {x y : ℝ} (a b : ℝ) (hx : 0 < x) (hy : 0 < y) (hs : x+y ≤ 1) :
    0 ≤ magnitude x y a b :=
  ge_of_tendsto (mode_sum a b hx hy hs) (Filter.Eventually.of_forall fun _ =>
    Finset.sum_nonneg fun n _ => mul_nonneg (coeff_pos n).le (add_nonneg (sq_nonneg _)
      (sq_nonneg _)))

end
end HeunSpectralTrees.Spatial
