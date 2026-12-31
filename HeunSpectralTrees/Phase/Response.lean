module
public import HeunSpectralTrees.Phase.Vertices
public import HeunSpectralTrees.Phase.Masses
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two complex coefficients on a directed arc and the support-function estimate. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase
open Real Complex intervalIntegral
open scoped ComplexConjugate

def kernel (a t : ℝ) : ℂ := Complex.exp (-I * ((2*π*a*t:ℝ):ℂ))

def B₀ (a : ℝ) : ℂ := ∫ t in (0:ℝ)..1, (1-(t:ℂ))*kernel a t

def B₁ (a : ℝ) : ℂ := ∫ t in (0:ℝ)..1, (t:ℂ)*kernel a t

def response (a x y : ℝ) : ℂ := B₀ a*x + B₁ a*y

def contrast (a b x y z : ℝ) : ℂ := response a x y - response (-b) x z

def TestedNorm (a b W : ℝ) : Prop :=
  ∀ {x y z : ℝ}, Test a b x y z → ‖contrast a b x y z‖ ≤ W

theorem kernel_cont (a : ℝ) : Continuous (kernel a) := by unfold kernel; fun_prop

theorem kernel_norm (a t : ℝ) : ‖kernel a t‖ = 1 := by
  unfold kernel
  rw [mul_comm, mul_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

theorem kernel_neg (a t : ℝ) : kernel (-a) t = conj (kernel a t) := by
  unfold kernel
  rw [← Complex.exp_conj]
  simp [mul_neg,map_ofNat]

theorem response_eq (a x y : ℝ) :
    response a x y =
      ∫ t in (0:ℝ)..1, ((x+(y-x)*t:ℝ):ℂ)*kernel a t := by
  have h := kernel_cont a
  unfold response B₀ B₁
  rw [← integral_mul_const,← integral_mul_const,← integral_add
    (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..)]
  apply integral_congr
  intro t _
  push_cast
  ring

theorem response_neg (a x y : ℝ) : response (-a) x y = conj (response a x y) := by
  rw [response_eq,response_eq,integral_of_le zero_le_one,integral_of_le zero_le_one,
    ← integral_conj]
  simp only [map_mul,Complex.conj_ofReal,kernel_neg]

theorem contrast_mirror (a b x y z : ℝ) :
    ‖contrast b a x z y‖ = ‖contrast a b x y z‖ := by
  unfold contrast
  rw [response_neg,response_neg,← Complex.norm_conj (response b x z - _),
    map_sub,starRingEnd_self_apply,norm_sub_rev]

theorem project (a b x y z : ℝ) (w : ℂ) :
    (w*contrast a b x y z).re =
      (w*(B₀ a-B₀ (-b))).re*x+(w*B₁ a).re*y+(-(w*B₁ (-b)).re)*z := by
  unfold contrast response
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem TestedNorm.le {a b W x y z : ℝ} (ok : TestedNorm a b W) (hb : 0 < b)
    (hba : b ≤ a) (hs : a+b ≤ 1) (h : Slabs a b x y z) : ‖contrast a b x y z‖ ≤ W := by
  let w := contrast a b x y z
  have bound : Tested a b (conj w*(B₀ a-B₀ (-b))).re (conj w*B₁ a).re
      (-(conj w*B₁ (-b)).re) (‖w‖*W) := by
    intro X Y Z hXYZ
    rw [← project]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (ok hXYZ) (norm_nonneg w)
  have aux := bound.le hb hba hs h
  rw [← project] at aux
  change (conj w * w).re ≤ ‖w‖*W at aux
  rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,sq] at aux
  rcases (norm_nonneg w).eq_or_lt with hw|hw
  · change ‖w‖ ≤ W
    rw [← hw]
    exact (norm_nonneg _).trans (ok .A)
  · exact (mul_le_mul_iff_right₀ hw).mp aux

theorem response_weight {v : ℝ → ℝ} {a q u : ℝ} (hl : LinearArc v (2*π*a))
    (hn : 0 < π*q*(1-u)) :
    angularMean a (fun θ => ((velocityMean v-v θ:ℝ):ℂ)*Complex.exp (-I*θ)) =
      ((π*q*(1-u):ℝ):ℂ)*response a (velocity v q u 0) (velocity v q u a) := by
  rw [response_eq,← integral_const_mul]
  apply integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [← (segment_velocity hl q u t ht),← mul_assoc,← Complex.ofReal_mul]
  unfold velocity
  rw [mul_div_cancel₀ _ hn.ne',← mul_assoc]
  rfl

end HeunSpectralTrees.Phase
