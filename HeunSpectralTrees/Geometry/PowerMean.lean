module

public import HeunSpectralTrees.Geometry.Average
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Radial integration with a vanishing power weight -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Set MeasureTheory Metric Filter
open scoped Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {b : ℝ} {f : ℂ → ℂ} {z : ℂ}

def powerMean (b : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, (t^b:ℝ) * f (t*z)

theorem analytic_powerMean {F : E × ℂ → ℂ} {p : E}
    (hF : AnalyticAt ℂ F (p,0)) (hb : 0 ≤ b) :
    AnalyticAt ℂ (fun q : E × ℂ => powerMean b (fun x => F (q.1,x)) q.2) (p,0) := by
  let L := fun t : ℝ => (ContinuousLinearMap.fst ℂ E ℂ).prod
    ((t:ℂ) • ContinuousLinearMap.snd ℂ E ℂ)
  have hl : Continuous L := by
    have h : L = fun t : ℝ => (ContinuousLinearMap.fst ℂ E ℂ).prod (0 : E × ℂ →L[ℂ] ℂ) +
        (t:ℂ) • ((0 : E × ℂ →L[ℂ] E).prod (ContinuousLinearMap.snd ℂ E ℂ)) := by
      ext t x <;> simp [L]
    rw [h]
    exact continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hn (t : ℝ) (ht : t ∈ Icc 0 1) : ‖L t‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    change ‖(q.1,(t:ℂ)*q.2)‖ ≤ _
    rw [Prod.norm_def,Prod.norm_def,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ht.1,one_mul]
    exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht.2)
  have he (t : ℝ) : L t (p,0) = (p,0) := by
    change (p,(t:ℂ)*0) = _
    rw [mul_zero]
  have hw : Continuous (fun t : ℝ => ((t^b:ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_id.rpow_const fun _ => Or.inr hb)
  exact analytic_average hF hl hn he hw (fun t ht => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ht.1 _)]
    exact Real.rpow_le_one ht.1 ht.2 hb)

theorem powerMean_rescale (b : ℝ) (f : ℂ → ℂ) (z : ℂ) {u : ℝ} (hu : 0 < u) :
    (u^(b+1):ℝ) * powerMean b f (u*z) =
      ∫ r in (0:ℝ)..u, (r^b:ℝ) * f (r*z) := by
  have h := intervalIntegral.smul_integral_comp_mul_right
    (fun r : ℝ => ((r^b:ℝ):ℂ) * f (r*z)) (a := 0) (b := 1) u
  rw [zero_mul,one_mul,Complex.real_smul] at h
  rw [← h,powerMean,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro r hr
  dsimp only
  rw [Real.mul_rpow hr.1 hu.le, Real.rpow_add hu, Real.rpow_one,
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,mul_assoc (r:ℂ) (u:ℂ) z]
  ring

theorem powerMean_identity (hb : 0 ≤ b)
    (hf : ∀ r ∈ Ioo (-1:ℝ) 2, ContinuousAt f (r*z))
    (hh : DifferentiableAt ℂ (powerMean b f) z) :
    (b+1:ℂ) * powerMean b f z + z * deriv (powerMean b f) z = f z := by
  let F := fun r : ℝ => ((r^b:ℝ):ℂ) * f (r*z)
  have hF (r) (hr : r ∈ Ioo (-1:ℝ) 2) : ContinuousAt F r := by
    have hc := Complex.continuous_ofReal.comp (continuous_id.rpow_const fun _ => Or.inr hb)
    exact hc.continuousAt.mul ((hf r hr).comp' (f := fun r : ℝ => (r:ℂ)*z) (by fun_prop))
  have hi : IntervalIntegrable F volume 0 1 :=
    (continuousOn_of_forall_continuousAt (fun t (ht : t ∈ Icc (0:ℝ) 1) =>
      hF t ⟨by linarith [ht.1],by linarith [ht.2]⟩)).intervalIntegrable_of_Icc zero_le_one
  have h₁ : (1:ℝ) ∈ Ioo (-1:ℝ) 2 := ⟨by norm_num,by norm_num⟩
  have hl := intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hF 1 h₁) (hF _ h₁)
  have hpow : HasDerivAt (fun r : ℝ => ((r^(b+1):ℝ):ℂ)) (b+1:ℂ) 1 := by
    simpa only [Real.one_rpow,mul_one,Complex.ofReal_add,Complex.ofReal_one] using
      (Real.hasDerivAt_rpow_const (x := 1) (p := b+1) (Or.inl one_ne_zero)).ofReal_comp
  have hg : HasDerivAt (fun r : ℝ => powerMean b f (r*z))
      (deriv (powerMean b f) z * z) 1 := by
    have hd : HasDerivAt (fun r : ℂ => r*z) z ((1:ℝ):ℂ) := by
      simpa using ((hasDerivAt_id' ((1:ℝ):ℂ)).mul_const z)
    have h' : DifferentiableAt ℂ (powerMean b f) (((1:ℝ):ℂ)*z) := by simpa using hh
    simpa using (h'.hasDerivAt.comp ((1:ℝ):ℂ) hd).comp_ofReal
  have he := (hpow.mul hg).unique (hl.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds zero_lt_one] with r hr
    exact powerMean_rescale b f z hr))
  simpa [F,mul_comm z] using he

end HeunSpectralTrees.Geometry
