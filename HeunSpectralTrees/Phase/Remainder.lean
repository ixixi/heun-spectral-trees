module
public import HeunSpectralTrees.Phase.Response
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A second-order error estimate for simultaneous changes of width and endpoint data. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase
open Real Complex intervalIntegral

theorem wave_error (x : ℝ) :
    ‖Complex.exp (I*x) - 1 - I*x‖ ≤ x^2/2 := by
  rw [← wave_mul,← mul_sub_one,norm_mul,norm_mul,norm_I,one_mul,norm_real,
    Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (wave_one x) (abs_nonneg _)).trans ?_
  rw [← mul_div_assoc,abs_mul_abs_self]
  exact le_of_eq (by ring)

theorem exp_error (x y d : ℝ) :
    ‖((x+y:ℝ):ℂ)*Complex.exp (I*d) - x - (y+(x:ℂ)*(I*d))‖ ≤
      |x| * (d^2/2) + |y| * |d| := by
  rw [show ((x+y:ℝ):ℂ)*Complex.exp (I*d) - x - (y+(x:ℂ)*(I*d)) =
    (x:ℂ)*(Complex.exp (I*d) - 1 - I*d) + (y:ℂ)*(Complex.exp (I*d) - 1) by
      push_cast; ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (wave_error d) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (by simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := d))
      (abs_nonneg _))

def blend (x y t : ℝ) := x+(y-x)*t

theorem abs_blend {x y t B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : |blend x y t| ≤ B := by
  rw [abs_le] at hx hy ⊢
  unfold blend
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hy.1 ht.1]
  · linarith only [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hy.2 ht.1]

def firstOrder (a x y da dx dy t : ℝ) : ℂ :=
  (((blend dx dy t:ℝ):ℂ) + (blend x y t:ℂ)*(I*((-(2*π*da*t):ℝ):ℂ)))*kernel a t

theorem perturb (a x y da dx dy r t : ℝ) :
    ‖((blend (x+r*dx) (y+r*dy) t:ℝ):ℂ)*kernel (a+r*da) t -
      ((blend x y t:ℝ):ℂ)*kernel a t - (r:ℂ)*firstOrder a x y da dx dy t‖ ≤
    |blend x y t| * ((-(2*π*(r*da)*t))^2/2) + |r*blend dx dy t| * |-(2*π*(r*da)*t)| := by
  let d := -(2*π*(r*da)*t)
  have e : kernel (a+r*da) t = Complex.exp (I*d)*kernel a t := by
    unfold kernel
    rw [← Complex.exp_add]
    congr 1
    unfold d
    push_cast
    ring
  rw [e]
  have h := exp_error (blend x y t) (r*blend dx dy t) d
  rw [← mul_one (‖_‖ : ℝ),← kernel_norm a t,← norm_mul] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  unfold firstOrder blend d
  push_cast
  ring

theorem perturb_le {x y da dx dy t A L : ℝ} (hx : |x| ≤ 3) (hy : |y| ≤ 3)
    (ha : |da| ≤ A) (hdx : |dx| ≤ L) (hdy : |dy| ≤ L) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (a r : ℝ) :
    ‖((blend (x+r*dx) (y+r*dy) t:ℝ):ℂ)*kernel (a+r*da) t -
      ((blend x y t:ℝ):ℂ)*kernel a t - (r:ℂ)*firstOrder a x y da dx dy t‖ ≤
      60*A^2*r^2*t^2 + (32/5)*A*L*r^2*t := by
  have hA := (abs_nonneg _).trans ha
  have hL := (abs_nonneg _).trans hdx
  have hδ : |-(2*π*(r*da)*t)| ≤ 2*π*(|r| * A)*t := by
    rw [abs_neg,abs_mul,abs_mul,abs_mul r da,abs_of_nonneg ht.1,
      abs_of_nonneg (by positivity : 0 ≤ 2*π)]
    gcongr; exact ht.1
  have hδ' : (-(2*π*(r*da)*t))^2 ≤ (2*π*(|r| * A)*t)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hδ _
  have ht' := ht.1
  refine (perturb ..).trans (add_le_add ?_ ?_)
  · refine (mul_le_mul (abs_blend hx hy ht) (div_le_div_of_nonneg_right hδ' (by norm_num))
      (by positivity) (by norm_num)).trans ?_
    calc
      _ = (6*π^2)*A^2*r^2*t^2 := by rw [mul_pow,mul_pow,mul_pow,mul_pow,sq_abs]; ring
      _ ≤ _ := by
        have hh : 6*π^2 ≤ 60 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
        gcongr
  · rw [abs_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (abs_blend hdx hdy ht) (abs_nonneg _))
      hδ (abs_nonneg _) (by positivity)).trans ?_
    calc
      _ = (2*π)*A*L*r^2*t := by rw [← sq_abs r]; ring
      _ ≤ _ := by
        have hh : 2*π ≤ 32/5 := by linarith [Real.pi_lt_d2]
        gcongr

end HeunSpectralTrees.Phase
