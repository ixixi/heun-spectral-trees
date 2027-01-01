module

public import HeunSpectralTrees.Selection.ChartImage
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! # The area element in logarithmic coordinates based at an arbitrary ray -/

namespace HeunSpectralTrees.Finite.Low

open MeasureTheory Set Complex
open scoped Real

noncomputable section

def logPanel (a b : ℝ) := (univ : Set ℝ) ×ˢ Ioc a b

def turnDomain (a : ℝ) := measurableEquivRealProd ⁻¹' logPanel a (a+2*π)

theorem turn_inj (a : ℝ) : InjOn exp (turnDomain a) := by
  let c := ((a+π:ℝ):ℂ)*I
  have hc : c.im = a+π := by simp [c]
  have h (x : ℂ) (hx : x ∈ turnDomain a) :
      -π < (x-c).im ∧ (x-c).im ≤ π := by
    have hh : x.im ∈ Ioc a (a+2*π) := hx.2
    rw [sub_im,hc]
    constructor <;> linarith [hh.1,hh.2]
  intro x hx y hy he
  suffices hh : x-c = y-c by linear_combination hh
  have hx' := h x hx
  have hy' := h y hy
  exact exp_inj_of_neg_pi_lt_of_le_pi hx'.1 hx'.2 hy'.1 hy'.2
    (by rw [exp_sub,exp_sub,he])

theorem turn_image (a : ℝ) : exp '' turnDomain a = ({0}:Set ℂ)ᶜ := by
  ext z
  constructor
  · rintro ⟨w,_,rfl⟩
    exact exp_ne_zero w
  intro hz
  let c := ((a+π:ℝ):ℂ)*I
  have hc : c.im = a+π := by simp [c]
  let w := z/exp c
  have hw : w ≠ 0 := div_ne_zero hz (exp_ne_zero c)
  refine ⟨log w+c,⟨mem_univ _,?_⟩,?_⟩
  · change (log w+c).im ∈ Ioc a (a+2*π)
    rw [add_im,hc]
    constructor
    · linarith [neg_pi_lt_log_im w]
    linarith [log_im_le_pi w]
  rw [exp_add,exp_log hw]
  exact div_mul_cancel₀ _ (exp_ne_zero c)

def logDensity (f : ℂ → ℝ) (p : ℝ × ℝ) :=
  ‖exp (p.1+p.2*I)‖^2 * f (exp (p.1+p.2*I))

theorem log_change (a : ℝ) (f : ℂ → ℝ) :
    (∫ x, f x) = ∫ p in logPanel a (a+2*π), logDensity f p := by
  have hs : MeasurableSet (turnDomain a) :=
    measurableEquivRealProd.measurable (MeasurableSet.univ.prod measurableSet_Ioc)
  have hd := integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun z _ => (((Complex.hasDerivAt_exp z).differentiableAt).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
    (turn_inj a) f
  rw [turn_image,restrict_compl_singleton] at hd
  rw [hd,← volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    measurableEquivRealProd.measurableEmbedding]
  apply setIntegral_congr_fun hs
  intro z _
  dsimp only [logDensity,measurableEquivRealProd_apply]
  rw [Selection.holomorphic_jacobian ((Complex.hasDerivAt_exp z).differentiableAt),
    Complex.deriv_exp,abs_of_nonneg (sq_nonneg _),re_add_im,smul_eq_mul]

end
end HeunSpectralTrees.Finite.Low
