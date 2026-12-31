module

public import HeunSpectralTrees.Main.OuterHeight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A common first-order error bound for the normalized radial integral -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator
open Filter Bornology MeasureTheory Set

variable {k : ℕ} (A : Operator k) {t : ℂ} {C : ℝ}

theorem radial_normalization (hc : ∀ w : ℂ, ‖w‖ ≤ 1 →
    ContinuousAt (dslope (A.outgoing t) 0) w)
    (he : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖A.branchValue (w/t)-1‖ ≤ C*(‖w‖/‖t‖)) :
    |A.radialHeight t - Real.log ‖t‖ - heightConstant k| ≤ C/‖t‖ := by
  let F := fun x : ℝ => dslope (A.outgoing t) 0 x
  let G := fun x : ℝ => (1-(1-x)^(1/(k:ℝ)))/x
  have hh : ContinuousOn F (Icc 0 1) := by
    intro x hx
    have h : ‖(x:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2
    exact ((hc x h).comp' (f:=Complex.ofReal) (x:=x)
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hi : IntegrableOn F (Icc 0 1) volume := hh.integrableOn_compact isCompact_Icc
  have hi' : Integrable F (volume.restrict (Ioc 0 1)) := hi.mono_set Ioc_subset_Icc_self
  have hg : Integrable G (volume.restrict (Ioc 0 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (heightConstant_integrable A.pos)
  have hb : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), ‖(F x).re + G x‖ ≤ C / ‖t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1.le]
    have h := he x (hx'.trans_le hx.2)
    rw [hx'] at h
    have hl := (Complex.abs_re_le_norm _).trans h
    rw [Complex.sub_re,Complex.one_re] at hl
    let a := (1-x)^((k:ℝ)⁻¹)
    have ha : 0 ≤ a := Real.rpow_nonneg (sub_nonneg.mpr hx.2) _
    have ha' : a ≤ 1 := Real.rpow_le_one (sub_nonneg.mpr hx.2)
      (sub_le_self _ hx.1.le) (by positivity)
    have hf : (F x).re = (a*(A.branchValue (x/t)).re-1)/x := by
      dsimp only [F,a]
      rw [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hx.1.ne'),slope_def_field,sub_zero,
        outgoing_zero,Complex.div_ofReal_re,Complex.sub_re,Complex.one_re,outgoing,
        ← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_one,
        ← Complex.ofReal_sub,← Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
      simp [Complex.mul_re]
    have hG : G x = (1-a)/x := by simp [G,a,one_div]
    rw [hf,hG,← add_div,show a*(A.branchValue (x/t)).re-1+(1-a) =
      a*((A.branchValue (x/t)).re-1) by ring,Real.norm_eq_abs,abs_div,abs_mul,
      abs_of_nonneg ha,abs_of_pos hx.1,div_le_iff₀ hx.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans (hl.trans (by apply le_of_eq; ring))
  have h := norm_setIntegral_le_of_norm_le_const_ae
    (f:=fun x => (F x).re + G x) (by simp : volume (Ioc (0:ℝ) 1) < ⊤) hb
  have hir : Integrable (fun x => (F x).re) (volume.restrict (Ioc 0 1)) := hi'.re
  have hF : (∫ x in Ioc (0:ℝ) 1, (F x).re) = (∫ x in Ioc (0:ℝ) 1, F x).re := integral_re hi'
  rw [integral_add hir hg,hF,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,
    mul_one,Real.norm_eq_abs] at h
  rw [← A.extendedPrimitive_at_one hc]
  simp only [extendedPrimitive,rayIntegral,mul_one,heightConstant,
    intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  rw [← abs_neg]
  convert h using 1
  congr 1
  dsimp only [F,G]
  ring

end HeunSpectralTrees.Operator
