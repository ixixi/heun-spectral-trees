module

public import HeunSpectralTrees.Selection.GlueCylinder
public import HeunSpectralTrees.Selection.GlueShore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The flat coordinate on the far right of a logarithmic strip
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Bornology
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t z b : ℂ} {P U : ℂ → ℂ}

def rightEnd : Filter ℂ := comap Complex.re atTop

def endParameter (b w : ℂ) := b * Complex.exp w

def cylinderInverse (U : ℂ → ℂ) (b w : ℂ) := U (endParameter b w)

theorem endParameter_limit (hb : b ≠ 0) :
    Tendsto (endParameter b) rightEnd (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  have hr : Tendsto Complex.re rightEnd atTop := tendsto_comap
  simpa only [endParameter,norm_mul,Complex.norm_exp,Function.comp_apply] using
    (Real.tendsto_exp_atTop.comp hr).const_mul_atTop (norm_pos_iff.mpr hb)

theorem endParameter_nonzero (hb : b ≠ 0) (w : ℂ) : endParameter b w ≠ 0 :=
  mul_ne_zero hb (Complex.exp_ne_zero _)

theorem CylinderChart.flat (h : CylinderChart k Q t P U)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hb : b ≠ 0) :
    ∀ᶠ w in rightEnd, flatImage k Q t (cylinderInverse U b) id w ∧
      endDifferential k Q t (cylinderInverse U b w) * deriv (cylinderInverse U b) w = 1 := by
  let g := cylinderInverse U b
  have hl := endParameter_limit hb
  have hg : Tendsto g rightEnd (cobounded ℂ) := h.escape_inv.comp hl
  have hn : ∀ᶠ w in rightEnd, g w ≠ 0 :=
    (tendsto_norm_cobounded_atTop.comp hg).eventually (eventually_gt_atTop (0:ℝ)) |>.mono
      fun _ h ↦ norm_pos_iff.mp h
  have h₀ : ∀ᶠ z in cobounded ℂ, ∀ᶠ y in 𝓝 z, exteriorMap P (U y) = y := by
    obtain ⟨R,_,hR⟩ := atTop_basis_Ioi.cobounded_of_norm.eventually_iff.mp h.inverse
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)] with z hz
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with y hy
    exact (hR (show y ∈ norm ⁻¹' Ioi R from hy)).2.2
  filter_upwards [hl.eventually h.inverse,hl.eventually h₀,hg.eventually h.differential,hn]
    with w hw h₁ h₂ h₃
  have ha : AnalyticAt ℂ (endParameter b) w := analyticAt_const.mul analyticAt_id.cexp'
  have hi : AnalyticAt ℂ g w := hw.1.comp ha
  have he : HasDerivAt (endParameter b) (endParameter b w) w :=
    (Complex.hasDerivAt_exp w).const_mul b
  have he' : HasDerivAt (exteriorMap P ∘ g) (endParameter b w) w :=
    he.congr_of_eventuallyEq (ha.continuousAt.eventually h₁)
  have hh := (h₂.comp w hi.differentiableAt.hasDerivAt).unique he'
  have hv : endDifferential k Q t (g w) * deriv g w = 1 := by
    apply mul_left_cancel₀ (endParameter_nonzero hb w)
    rw [← mul_assoc,mul_one]
    have hv₀ : exteriorMap P (g w) = endParameter b w := hw.2.2
    rw [hv₀] at hh
    exact hh
  have hp := congrArg (· ^ k) hv
  rw [mul_pow,endDifferential_pow hk hd t h₃,one_pow,div_mul_eq_mul_div] at hp
  have hq : Q.eval (g w) ≠ 0 := by
    intro h
    rw [h,div_zero] at hp
    exact zero_ne_one hp
  have heq := (div_eq_one_iff_eq hq).mp hp
  have ht : g w ≠ t := sub_ne_zero.mp (left_ne_zero_of_mul (heq.trans_ne hq))
  exact ⟨⟨hi,analyticAt_id,ht,hq,by simp,by simpa [g] using heq⟩,hv⟩

end HeunSpectralTrees.Selection
