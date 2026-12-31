module

public import HeunSpectralTrees.Main.MarkCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Holomorphic vector weights and rigidity on a level set of the height -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Filter Topology Complex
variable {k : ℕ} {X Y : Fin (k+1) → ℂ}
    {G : (Fin (k+1) → ℂ) → (Fin (k+1) → ℂ)} {R : (Fin (k+1) → ℂ) → ℂ}

def multiplier (N : ℝ) (w : ℂ) : ℂ :=
  exp ((N:ℂ) * (-I*w))

theorem multiplier_norm (N : ℝ) (w : ℂ) : ‖multiplier N w‖ = Real.exp (N*w.im) := by
  rw [multiplier,norm_exp]
  simp

theorem analytic_multiplier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {p : E} (hf : AnalyticAt ℂ f p) (N : ℝ) :
    AnalyticAt ℂ (fun y => multiplier N (f y)) p :=
  (analyticAt_const.mul (analyticAt_const.mul hf)).cexp'

theorem constant_im_of_localMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {p : E} (hf : AnalyticAt ℂ f p)
    (hh : ∀ᶠ x in 𝓝 p, (f x).im ≤ (f p).im) :
    ∀ᶠ x in 𝓝 p, (f x).im = (f p).im := by
  have hu : IsLocalMax (norm ∘ (fun x => multiplier 1 (f x))) p := by
    filter_upwards [hh] with x hx
    simpa only [Function.comp_apply,multiplier_norm,one_mul,Real.exp_le_exp] using hx
  filter_upwards [Complex.eventually_eq_of_isLocalMax_norm
    ((analytic_multiplier hf 1).eventually_analyticAt.mono fun _ h => h.differentiableAt) hu]
    with x hx
  simpa only [multiplier_norm,one_mul,Real.exp_eq_exp] using congrArg norm hx

theorem barrier_eq_of_weight (hk : 2 ≤ k) (hX : divisorProduct X ≠ 0)
    (hY : divisorProduct Y ≠ 0) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : a • weightedRoots Y = b • weightedRoots X) :
    barrierValue Y = barrierValue X := by
  have hh : (a*divisorProduct Y) • Y = (b*divisorProduct X) • X := by
    rw [mul_smul,mul_smul]
    apply (EuclideanSpace.equiv (Fin (k+1)) ℂ).symm.injective
    rw [map_smul,map_smul]
    exact he
  let c := (a * divisorProduct Y)⁻¹ * (b * divisorProduct X)
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero (mul_ne_zero ha hY)) (mul_ne_zero hb hX)
  have hy : Y = c • X := by
    unfold c
    rw [mul_smul,← hh,inv_smul_smul₀ (mul_ne_zero ha hY)]
  rw [hy,barrier_scaling hk hc]

theorem tilted_rigidity (hk : 2 ≤ k) (hX : divisorProduct X ≠ 0) (N : ℝ)
    (ha : AnalyticAt ℂ G X) (hr : AnalyticAt ℂ R X)
    (h₀ : G X = X)
    (hh : ∀ᶠ Y in 𝓝 X, metricHeight k (rootPolynomial (G Y)) 0 =
      metricHeight k (rootPolynomial X) 0)
    (hm : ∀ᶠ Y in 𝓝 X, cost N (G Y) (R Y) ≤ cost N X (R X)) :
    ∀ᶠ Y in 𝓝 X, G Y = X := by
  let f := fun Y => multiplier N (R Y) • weightedRoots (G Y)
  have hf : AnalyticAt ℂ f X :=
    (analytic_multiplier hr N).smul ((weightedRoots_analytic (G X)).comp ha)
  have hmax : IsLocalMax (norm ∘ f) X := by
    change ∀ᶠ Y in 𝓝 X, ‖f Y‖ ≤ ‖f X‖
    filter_upwards [hh,hm] with Y hy hm'
    rw [cost,cost,barrierValue,barrierValue,hy,mul_right_comm,mul_right_comm (‖weightedRoots X‖)] at hm'
    dsimp only [f]
    rw [h₀,norm_smul,norm_smul,multiplier_norm,multiplier_norm,mul_comm,
      mul_comm (Real.exp _)]
    exact (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp hm'
  have he := Complex.eventually_eq_of_isLocalMax_norm
    (hf.eventually_analyticAt.mono fun _ h => h.differentiableAt) hmax
  have ht := ha.continuousAt.tendsto
  rw [h₀] at ht
  apply weighted_maximum hX ha h₀
  filter_upwards [he,hh,ht.eventually ((divisor_analytic X).continuousAt.eventually_ne hX)]
    with Y hy hy' hY
  dsimp only [f] at hy
  rw [h₀] at hy
  have hv := barrier_eq_of_weight hk hX hY (exp_ne_zero _) (exp_ne_zero _) hy
  rw [barrierValue,barrierValue,hy'] at hv
  exact (mul_right_cancel₀ (Real.exp_pos _).ne' hv).le

end HeunSpectralTrees.Transfer
