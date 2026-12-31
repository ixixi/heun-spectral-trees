module

public import HeunSpectralTrees.Main.RayFrame
public import HeunSpectralTrees.Main.RayHol
import Mathlib.Tactic.Ring

/-! # Adjoint weight and cancellation of the connection -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex
open scoped ComplexConjugate

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {γ : ℝ → ℂ} {ξ : Fin (k+1) → ℂ}
variable {D : ℂ → ℂ}

def multiplier (k : ℕ) (Q : ℂ[X]) (t : ℂ) (D : ℂ → ℂ) (z : ℂ) : ℂ :=
  metricWeight k Q t z * conj (D z)

theorem multiplier_law (hk : 0 < k) (ht : z ≠ t) (hq : Q.eval z ≠ 0)
    (hD : AnalyticAt ℂ D z) :
    ContDiffAt ℝ 1 (multiplier k Q t D) z ∧
    holTest (multiplier k Q t D) z = -2 * connection k Q t z * multiplier k Q t D z := by
  obtain ⟨V,ha,hv,he⟩ := local_frame hk ht hq
  have hV : ContDiffAt ℝ 1 V z := ha.contDiffAt.restrict_scalars ℝ
  have h₁ : ContDiffAt ℝ 1 (fun w => conj (V w)) z := conjCLE.contDiff.contDiffAt.comp z hV
  have h₂ : ContDiffAt ℝ 1 (fun w => conj (D w)) z :=
    conjCLE.contDiff.contDiffAt.comp z (hD.contDiffAt.restrict_scalars ℝ)
  have hW : ContDiffAt ℝ 1 (metricWeight k Q t) z := (hV.mul h₁).congr_of_eventuallyEq he
  refine ⟨hW.mul h₂,?_⟩
  unfold multiplier
  rw [hol_mul (hW.differentiableAt one_ne_zero) (h₂.differentiableAt one_ne_zero),
    hol_conjugate hD.differentiableAt,hol_congr he,
    hol_mul (hV.differentiableAt one_ne_zero) (h₁.differentiableAt one_ne_zero),
    hol_derivative hv,hol_conjugate ha.differentiableAt,he.eq_of_nhds]
  ring

theorem rational_analytic (hξ : Q.roots = ↑(List.ofFn ξ)) (ht : z ≠ t) (hq : Q.eval z ≠ 0)
    (F : ℂ → ℂ) : AnalyticAt ℂ (rationalPart ξ t F) z := by
  unfold rationalPart
  apply AnalyticAt.div_const
  apply AnalyticAt.sub
  · apply Finset.analyticAt_fun_sum
    exact fun i _ => analyticAt_const.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr (labelled_ne hξ hq i))
  exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr ht)

theorem source_multiplier (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (D χ : ℂ → ℂ) {s : ℝ} (hs : 0 < s) :
    source γ (fun z => multiplier k Q t D z * χ z) s =
      conj (deriv γ s ^ 2 * D (γ s)) * χ (γ s) := by
  have hv := hγ.velocity_ne_zero hk hd hQ hm hs
  have h := hγ.arclength hk hd hQ hm hs
  have he : (deriv γ s)^k = Q.eval (γ s)/(γ s-t) := by
    rw [←h,mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hγ.regular hk hd hm hs).1)]
  rw [source,multiplier,metricWeight_of_frame hk he,map_mul,map_pow]
  field_simp

end HeunSpectralTrees.Energy
