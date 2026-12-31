module

public import HeunSpectralTrees.Periods.Blend
public import HeunSpectralTrees.Main.Product
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Each beta split contributes one factor to the moment series -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real ENNReal

variable {a b : ℝ} {μ : Measure ℂ} {k : ℕ}

theorem single_factor_scaled (k : ℕ) (ξ : ℂ) (m : ℕ) :
    (m.factorial : ℂ) * PowerSeries.coeff m (Operator.rootFactor k ξ) =
      (ascPochhammer ℂ m).eval (k : ℂ)⁻¹ * ξ^m := by
  have h : PowerSeries.constantCoeff (PowerSeries.C (-ξ) * PowerSeries.X) = 0 := by simp
  rw [Operator.rootFactor, PowerSeries.coeff_subst'
    (PowerSeries.HasSubst.of_constantCoeff_zero' h), finsum_eq_single _ m]
  · simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_pow,
      ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
    rw [← mul_assoc, mul_comm (m.factorial : ℂ), Operator.choose_neg_factorial,
      neg_eq_neg_one_mul ξ, mul_pow, ← mul_assoc, mul_right_comm _ _ ((-1:ℂ)^m),
      ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  · intro j hj
    simp only [mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, ite_eq_right (Ne.symm hj), mul_zero, smul_zero]

def hasMomentProduct (μ : Measure ℂ) (b : ℝ) (f : PowerSeries ℂ) : Prop :=
  ∀ m : ℕ, (ascPochhammer ℂ m).eval (b : ℂ) * (∫ z, z^m ∂μ) =
    (m.factorial : ℂ) * PowerSeries.coeff m f

theorem dirac_moment_product (k : ℕ) (ξ : ℂ) :
    hasMomentProduct (Measure.dirac ξ) (k : ℝ)⁻¹ (Operator.rootFactor k ξ) := by
  intro m
  simp only [integral_dirac, Complex.ofReal_inv, Complex.ofReal_natCast, single_factor_scaled]

theorem blend_moment_integral (ha : 0 < a) (hb : 0 < b) [IsFiniteMeasure μ]
    (hc : IsCompact μ.support) (ξ : ℂ) (m : ℕ) :
    (∫ z, z^m ∂betaBlend a b ξ μ) =
      ∑ i ∈ Finset.range (m+1), (m.choose i : ℂ) * ξ^i *
        ((ascPochhammer ℂ i).eval (a : ℂ) * (ascPochhammer ℂ (m-i)).eval (b : ℂ) /
          (ascPochhammer ℂ (i+(m-i))).eval ((a+b : ℝ) : ℂ) *
          ∫ z, z^(m-i) ∂μ) := by
  have := isProbabilityMeasureBeta ha hb
  let G (i : ℕ) (p : ℝ × ℂ) :=
    (m.choose i : ℂ) * ξ^i * (((p.1:ℂ)^i * (1-p.1 : ℂ)^(m-i)) * p.2^(m-i))
  have hg (i : ℕ) : Integrable (G i) ((betaMeasure a b).prod μ) := by
    have h : Continuous (G i) := by unfold G; fun_prop
    have hi := h.continuousOn.integrableOn_compact (μ := (betaMeasure a b).prod μ)
      ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod hc)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (blend_conull ha hb)] at hi
  have he (p : ℝ × ℂ) : blend ξ p ^ m = ∑ i ∈ Finset.range (m+1), G i p := by
    rw [blend,add_pow]
    apply Finset.sum_congr rfl
    intro i _
    unfold G
    simp only [mul_pow]
    ring
  rw [betaBlend,integral_map (blend_continuous ξ).measurable.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun z : ℂ => z^m) _)]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hg i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold G
  rw [integral_const_mul,integral_prod_mul
    (fun x : ℝ => (x:ℂ)^i * (1-x:ℂ)^(m-i)) (fun z : ℂ => z^(m-i)),
    beta_mixed_moment ha hb]

theorem blend_moment_product (hk : 0 < k) (hb : 0 < b) [IsFiniteMeasure μ]
    (hc : IsCompact μ.support) {f : PowerSeries ℂ} (hf : hasMomentProduct μ b f) (ξ : ℂ) :
    hasMomentProduct (betaBlend (k : ℝ)⁻¹ b ξ μ) ((k : ℝ)⁻¹+b)
      (Operator.rootFactor k ξ * f) := by
  have ha : 0 < (k : ℝ)⁻¹ := by positivity
  intro m
  rw [blend_moment_integral ha hb hc, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hd := pochhammer_ne (add_pos ha hb) m
  simp only [Nat.add_sub_of_le him]
  rw [← Nat.choose_mul_factorial_mul_factorial him, Nat.cast_mul, Nat.cast_mul]
  calc
    _ = (m.choose i : ℂ) *
        ((ascPochhammer ℂ i).eval (↑((k:ℝ)⁻¹) : ℂ) * ξ^i) *
        ((ascPochhammer ℂ (m-i)).eval (b:ℂ) * (∫ z, z^(m-i) ∂μ)) := by
          rw [div_mul_eq_mul_div, ← mul_div_assoc, mul_div_cancel₀ _ hd]
          ring
    _ = _ := by
      rw [hf, Complex.ofReal_inv, Complex.ofReal_natCast, ← single_factor_scaled]
      ring

end HeunSpectralTrees.Periods
