module

public import HeunSpectralTrees.Main.RaySecant
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniform integrable majorant for two opposite normal translates -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex Metric

variable {a C : ℝ} {R : ℝ → ℂ}

theorem quadratic_bound (hC : 1 ≤ C) (hR : ∀ u, 0 ≤ u → ‖R u‖ ≤ C)
    (ha : R a = 1) (hc : ContinuousAt R a) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x : ℝ, 0 ≤ a + ε*x →
      1+x^2 ≤ 4 * ‖R (a+ε*x)^2 + (x:ℂ)^2‖ := by
  have h₀ := ((hc.pow 2).sub_const 1).norm.eventually
    (ge_mem_nhds (show ‖R a ^ 2 - 1‖ < (1:ℝ)/2 by rw [ha]; norm_num))
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp h₀
  have hC' : 0 < C := lt_of_lt_of_le one_pos hC
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr (show 0 < 2*C by positivity))] with ε hε
  intro x hx
  have hx' : ‖(x:ℂ)^2‖ = x^2 := by rw [norm_pow,norm_real,Real.norm_eq_abs,sq_abs]
  rcases le_or_gt (2*C) |x| with h|h
  · have h₂ := norm_sub_norm_le ((x:ℂ)^2) (-(R (a+ε*x)^2))
    rw [hx',norm_neg,norm_pow,sub_neg_eq_add,add_comm ((x:ℂ)^2)] at h₂
    have h₃ := pow_le_pow_left₀ (by positivity) h 2
    rw [sq_abs] at h₃
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hR _ hx) 2]
  have hb : a+ε*x ∈ ball a r := by
    rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos hε.1]
    exact (mul_lt_mul_of_pos_left h hε.1).trans ((lt_div_iff₀ (by positivity)).mp hε.2)
  have h₁ : ‖R (a+ε*x)^2 - 1‖ ≤ 1/2 := he _ hb
  have h₂ := norm_sub_norm_le (1+(x:ℂ)^2) (-(R (a+ε*x)^2-1))
  rw [norm_neg,sub_neg_eq_add,show 1+(x:ℂ)^2+(R (a+ε*x)^2-1) =
    R (a+ε*x)^2+(x:ℂ)^2 by ring,
    show ‖1+(x:ℂ)^2‖ = 1+x^2 by
      rw [← ofReal_pow,← ofReal_one,← ofReal_add,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]] at h₂
  nlinarith [sq_nonneg x]

def scaledJump (R : ℝ → ℂ) (a ε x : ℝ) : ℂ :=
  if 0 < a+ε*x then (-2*I)*R (a+ε*x)^2 / (R (a+ε*x)^2 + (x:ℂ)^2) else 0

theorem scaledJump_bound (hC : 1 ≤ C) (hR : ∀ u, 0 ≤ u → ‖R u‖ ≤ C)
    (ha : R a = 1) (hc : ContinuousAt R a) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x : ℝ, ‖scaledJump R a ε x‖ ≤
      (8*C^2) * (1+x^2)⁻¹ := by
  filter_upwards [quadratic_bound hC hR ha hc] with ε hε
  intro x
  unfold scaledJump
  split_ifs with h
  · have hd := hε x h.le
    have hp : 0 < ‖R (a+ε*x)^2 + (x:ℂ)^2‖ := by nlinarith [sq_nonneg x]
    rw [norm_div,norm_mul,norm_mul,norm_neg,norm_ofNat,norm_I,mul_one,norm_pow,
      ←div_eq_mul_inv,div_le_div_iff₀ hp (by positivity)]
    calc
      _ ≤ 2*C^2*(4*‖R (a+ε*x)^2 + (x:ℂ)^2‖) := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hR _ h.le) 2)
          (by norm_num)) hd (by positivity) (by positivity)
      _ = _ := by ring
  rw [norm_zero]
  positivity

theorem scaledJump_limit (ha : 0 < a) (hr : R a = 1) (hc : ContinuousAt R a) (x : ℝ) :
    Tendsto (fun ε => scaledJump R a ε x) (𝓝[>] 0)
      (𝓝 ((-2*I) * ((1+x^2)⁻¹:ℝ))) := by
  have hu : Tendsto (fun ε => a+ε*x) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    simpa only [id_eq,zero_mul,add_zero] using
      (((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).mul_const x).const_add a)
  have ht := (hc.tendsto.comp hu).pow 2
  rw [hr,one_pow] at ht
  have hn : 1+(x:ℂ)^2 ≠ 0 := by
    rw [←ofReal_pow,←ofReal_one,←ofReal_add]
    exact ofReal_ne_zero.mpr (by positivity)
  have h := (ht.const_mul (-2*I)).div (ht.add_const ((x:ℂ)^2)) hn
  rw [mul_one,div_eq_mul_inv (-2*I) (1+(x:ℂ)^2)] at h
  rw [ofReal_inv,ofReal_add,ofReal_one,ofReal_pow]
  refine h.congr' ?_
  filter_upwards [hu.eventually (lt_mem_nhds ha)] with ε hε
  exact (ite_eq_left hε).symm

end HeunSpectralTrees.Energy
