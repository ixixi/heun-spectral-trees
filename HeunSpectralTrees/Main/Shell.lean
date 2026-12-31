module

public import HeunSpectralTrees.Main.OutgoingPrimitive
public import HeunSpectralTrees.Geometry.Proper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounded-cost shortcuts along a large circle -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology Metric Bornology Set Geometry MeasureTheory
variable {k : ℕ} (A : Operator k) {z w t : ℂ}

theorem outgoing_norm (ht : t ≠ 0) (hz : z ≠ 0) :
    ‖A.outgoing t (t/z)‖ = ‖z‖ * density k (A.Q k) t z := by
  rw [← norm_endFactor A.pos A.degree_top _ hz, ← endFactor_inv A.degree_top t hz,
    ← A.outgoing_at_inv ht hz,show (1:ℂ)/k = ((1/(k:ℝ):ℝ):ℂ) by simp,
    Complex.norm_cpow_real,norm_pow,← Real.rpow_natCast_mul (norm_nonneg _),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr A.pos.ne'),Real.rpow_one]

theorem shell_estimate_at
    (ht : ∀ w : ℂ, ‖w‖ ≤ 4 →
      AnalyticAt ℂ A.branchValue (w/t) ∧ ‖A.branchValue (w/t) - 1‖ < 1/2)
    (ht₀ : t ≠ 0) :
    ∀ z : ℂ, ‖t‖/4 ≤ ‖z‖ →
      density k (A.Q k) t z ≤ 40/‖t‖ := by
  intro z hz
  have hp := norm_pos_iff.mpr ht₀
  have hq : 0 < ‖z‖ := by linarith
  have hu : ‖t/z‖ ≤ 4 := by rw [norm_div,div_le_iff₀ hq]; linarith
  have h₁ : ‖A.branchValue (t/z/t)‖ ≤ 2 := by
    have h := norm_sub_norm_le (A.branchValue (t/z/t)) 1
    rw [norm_one] at h
    linarith [(ht _ hu).2]
  have h₂ : ‖(1-t/z)^((k:ℂ)⁻¹)‖ ≤ 5 := by
    have hk : (1:ℝ) ≤ k := by exact_mod_cast A.pos
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.norm_cpow_real]
    refine (Real.rpow_le_rpow (norm_nonneg _) (show ‖1-t/z‖ ≤ 5 from ?_)
      (by positivity : 0 ≤ (k:ℝ)⁻¹)).trans ?_
    · have h := norm_sub_le 1 (t/z)
      rw [norm_one] at h
      linarith
    exact Real.rpow_le_self_of_one_le (by norm_num) (inv_le_one_of_one_le₀ hk)
  have h₃ : ‖z‖ * density k (A.Q k) t z ≤ 10 := by
    rw [← A.outgoing_norm ht₀ (norm_pos_iff.mp hq),outgoing,norm_mul]
    exact (mul_le_mul h₂ h₁ (norm_nonneg _) (by norm_num)).trans (by norm_num)
  rw [le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right hz (density_nonneg k (A.Q k) t z)]

theorem shell_estimate :
    ∀ᶠ t in cobounded ℂ, ∀ z : ℂ, ‖t‖/4 ≤ ‖z‖ →
      density k (A.Q k) t z ≤ 40/‖t‖ := by
  filter_upwards [A.branchValue_uniform 4,eventually_ne_cobounded 0] with t ht ht₀
  exact A.shell_estimate_at ht ht₀

theorem shell_chord (hm : ∀ z, (A.Q k).rootMultiplicity z < k) (ht : t ≠ 0)
    (hu : ∀ z : ℂ, ‖t‖/4 ≤ ‖z‖ → density k (A.Q k) t z ≤ 40/‖t‖)
    (hz : ‖z‖ = ‖t‖) (hw : ‖w‖ = ‖t‖) (hl : ‖w-z‖ ≤ 3*‖t‖/2) :
    distanceTo k (A.Q k) t z {w} ≤ 60 := by
  by_cases e : w = z
  · rw [e,distanceTo_self]; norm_num
  let L := ‖w-z‖
  let v := (w-z) / (L:ℂ)
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  have hv : ‖v‖ = 1 := by
    rw [show v = (w-z)/(L:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hL,div_self hL.ne']
  have hv' : z + (L:ℂ)*v = w := by
    unfold v
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hL.ne')]
    ring
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
    ((density_on_line A.pos A.monic.ne_zero hm t z v hv).integrableOn_isCompact isCompact_Icc)
  have hb : (∫ x in (0:ℝ)..L, density k (A.Q k) t (z + (x:ℂ)*v)) ≤
      ∫ _x in (0:ℝ)..L, 40/‖t‖ := by
    refine intervalIntegral.integral_mono_on hL.le hi intervalIntegrable_const fun x hx => hu _ ?_
    have h₁ := norm_sub_norm_le z (z+(x:ℂ)*v)
    have h₂ := norm_sub_norm_le w (z+(x:ℂ)*v)
    rw [hz,sub_add_cancel_left,norm_neg,norm_mul,hv,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hx.1] at h₁
    rw [hw, ← hv',show z+(L:ℂ)*v-(z+(x:ℂ)*v) = ((L:ℂ)-x)*v by ring,
      norm_mul,hv,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hx.2)] at h₂
    change L ≤ 3*‖t‖/2 at hl
    linarith
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hb
  rw [← hv']
  refine ((distanceTo_le_chord k (A.Q k) t z v hv hL.le hi).trans hb).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr ht)]
  change L ≤ 3*‖t‖/2 at hl
  linarith

end HeunSpectralTrees.Operator
