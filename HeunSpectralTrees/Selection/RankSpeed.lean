module

public import HeunSpectralTrees.Selection.RankDirection
public import HeunSpectralTrees.Geometry.Sample
public import HeunSpectralTrees.Geometry.SampleHistory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A common variation formula for regular and cone charts
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k m : ℕ} {p v : Marked k} {γ : ℝ → ℂ} {s : ℝ}
    {U : Marked k × ℂ → ℂ} {a : ℂ}

def chartSpeed (U : Marked k × ℂ → ℂ) (p : Marked k) (γ : ℝ → ℂ) (s : ℝ) :=
  verticalPartial U p (γ s) * deriv γ s

def sampleShift (U : Marked k × ℂ → ℂ) (p v : Marked k) (γ : ℝ → ℂ) (s : ℝ) :=
  parameterPartial U p v (γ s) / chartSpeed U p γ s

theorem chart_speed_power (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hs : 0 < s)
    (he : a * U (p,γ s) ^ m * verticalPartial U p (γ s) ^ k =
      (γ s-p.2)/(rootPolynomial p.1).eval (γ s)) :
    a * U (p,γ s) ^ m * chartSpeed U p γ s ^ k = 1 := by
  have hd := natDegree_rootPolynomial p.1
  rw [chartSpeed,mul_pow,← mul_assoc,he,div_mul_eq_mul_div,
    hγ.arclength hk hd (monic_rootPolynomial p.1) hm hs,div_self (hγ.regular hk hd hm hs).2]

theorem chart_speed_log (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hs : 0 < s)
    (hu : AnalyticAt ℂ U (p,γ s))
    (he : ∀ᶠ q in 𝓝 (p,γ s), a * U q ^ m * verticalPartial U q.1 q.2 ^ k =
      (q.2-q.1.2)/(rootPolynomial q.1.1).eval q.2) :
    DifferentiableAt ℝ (chartSpeed U p γ) s ∧ chartSpeed U p γ s ≠ 0 ∧
    (m:ℂ) * (chartSpeed U p γ s / U (p,γ s)) +
      (k:ℂ) * (deriv (chartSpeed U p γ) s / chartSpeed U p γ s) = 0 := by
  have hd := natDegree_rootPolynomial p.1
  have hvel := (hγ.differentiableAt hk hd hm hs).hasDerivAt
  have hfc : AnalyticAt ℂ (fun w ↦ U (p,w)) (γ s) := analytic_at_slice hu
  have hf : HasDerivAt (fun t ↦ U (p,γ t)) (chartSpeed U p γ s) s :=
    hfc.differentiableAt.hasDerivAt.comp s hvel
  have hv : DifferentiableAt ℝ (chartSpeed U p γ) s :=
    (hfc.deriv.differentiableAt.hasDerivAt.comp s hvel).differentiableAt.mul
      (hγ.acceleration hk hd hm hs)
  have hpow : ∀ᶠ r in 𝓝 s, a * U (p,γ r) ^ m * chartSpeed U p γ r ^ k = 1 := by
    filter_upwards [lt_mem_nhds hs,
      ((continuous_const.prodMk hγ.2.1).tendsto s).eventually he] with r hr hr'
    exact chart_speed_power hγ hk hm hr hr'
  have hn := hpow.self_of_nhds.trans_ne one_ne_zero
  have ht := right_ne_zero_of_mul hn
  have ha := left_ne_zero_of_mul hn
  refine ⟨hv,fun e ↦ ht (by rw [e,zero_pow hk.ne']),?_⟩
  have hlog := (logDeriv_congr_nhds
    (f := fun r ↦ a * U (p,γ r) ^ m * chartSpeed U p γ r ^ k)
    (g := fun _ ↦ (1:ℂ)) hpow).self_of_nhds
  rw [logDeriv_fun_mul s ha ht ((hf.fun_pow m).const_mul a).differentiableAt
      (hv.fun_pow k),logDeriv_const_mul _ _ (left_ne_zero_of_mul ha),
    logDeriv_fun_pow hf.differentiableAt,logDeriv_fun_pow hv,logDeriv_const,
    logDeriv_apply,logDeriv_apply,hf.deriv] at hlog
  exact hlog

theorem chart_quotient_algebra {u D E S T w r M K : ℂ}
    (hs : S = w*r) (hn : S ≠ 0) (he : M * (S / u) + K * (T / S) = 0) :
    K * ((E*r*S - D*T)/S^2) = M * (D/u) + K * (E/w) := by
  have h₁ : M * (D/u) = -(K * (T/S) * (D/S)) := by
    rw [← neg_mul,← eq_neg_of_add_eq_zero_left he]
    rw [div_eq_mul_inv S u,div_eq_mul_inv D u]
    field_simp
  rw [h₁]
  have hw := left_ne_zero_of_mul (hs.symm.trans_ne hn)
  have hr := right_ne_zero_of_mul (hs.symm.trans_ne hn)
  rw [hs]
  field_simp
  ring

end HeunSpectralTrees.Selection
