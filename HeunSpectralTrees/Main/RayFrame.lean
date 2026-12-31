module

public import HeunSpectralTrees.Main.RayDifferential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # A regular frame for the reciprocal flat metric -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex
open scoped ComplexConjugate

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ}

def metricWeight (k : ℕ) (Q : ℂ[X]) (t z : ℂ) : ℂ :=
  ((density k Q t z : ℂ)⁻¹)^2

theorem metricWeight_of_frame (hk : 0 < k) {v : ℂ} (h : v^k = Q.eval z/(z-t)) :
    metricWeight k Q t z = v * conj v := by
  have h₁ : (v⁻¹)^k = (z-t)/Q.eval z := by rw [inv_pow,h,inv_div]
  rw [metricWeight,← density_of_kth_power hk h₁,norm_inv,ofReal_inv,inv_inv,
    mul_conj,normSq_eq_norm_sq,ofReal_pow]

theorem frame_gradient {v a x q r : ℂ} (hk : 0 < k) (hx : x ≠ 0) (hq : q ≠ 0)
    (he : v^k = q/x) (ha : (k:ℂ)*v^(k-1)*a*x+v^k = r) :
    a = -((1/x-r/q)/(k:ℂ))*v := by
  have hkc : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h₀ := (eq_div_iff hx).mp he
  have h₁ : (k:ℂ)*q*a*x + q*v = r*x*v := by
    linear_combination x * v * ha - (v+(k:ℂ)*a*x)*h₀ +
      (k:ℂ) * a * x^2 * (pow_sub_one_mul hk.ne' v).symm
  field_simp
  linear_combination h₁

theorem local_frame (hk : 0 < k) (ht : z ≠ t) (hq : Q.eval z ≠ 0) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V z ∧ HasDerivAt V (-(connection k Q t z)*V z) z ∧
      metricWeight k Q t =ᶠ[𝓝 z] fun w => V w * conj (V w) := by
  have hx := sub_ne_zero.mpr ht
  have ha : AnalyticAt ℂ (fun w => Q.eval w/(w-t)) z :=
    ((Q.differentiable).analyticAt z).div (analyticAt_id.sub analyticAt_const) hx
  obtain ⟨V,hV⟩ := local_kth_root hk ha (div_ne_zero hq hx)
  have h₁ : AnalyticAt ℂ V z := analyticAt_iff_eventually_differentiableAt.mpr
    (hV.mono fun _ h => h.1)
  have h₂ : (fun w => V w ^ k * (w-t)) =ᶠ[𝓝 z] fun w => Q.eval w := by
    filter_upwards [hV, (continuousAt_id.sub (continuousAt_const (y := t))).eventually_ne hx]
      with w hw h
    exact (eq_div_iff h).mp hw.2
  have h₃ := ((h₁.differentiableAt.hasDerivAt.pow k).fun_mul
    ((hasDerivAt_id' z).sub_const t)).congr_of_eventuallyEq h₂.symm
  rw [mul_one] at h₃
  have h₄ := h₃.deriv.symm
  rw [Polynomial.deriv] at h₄
  refine ⟨V,h₁,?_,hV.mono fun w hw => metricWeight_of_frame hk hw.2⟩
  rw [← show deriv V z = -(connection k Q t z)*V z from
    frame_gradient hk hx hq hV.self_of_nhds.2 h₄]
  exact h₁.differentiableAt.hasDerivAt

end HeunSpectralTrees.Energy
