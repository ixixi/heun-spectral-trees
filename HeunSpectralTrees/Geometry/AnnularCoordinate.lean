module

public import HeunSpectralTrees.Geometry.AnnularGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The moving annular coordinate is flat -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ z b : ℂ} {γ : ℝ → ℂ}
    {θ α ρ r s : ℝ} {V R : AnnularPair → ℂ} {ι : Type*} {l : Filter ι} {u : ι → ℂ}


def outerCoordinate (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ) (θ : ℝ)
    (V R : AnnularPair → ℂ) (q : ℂ × ℂ) : ℂ :=
  branchScale k m P ξ θ *
    annularValue (collisionExponent k m) V R q.1 (rayLog θ q.2)

def outerRate (k m : ℕ) (P : Polynomial ℂ) (ξ : ℂ) (θ : ℝ) (b z : ℂ) :=
  branchScale k m P ξ θ *
    (Complex.exp ((collisionExponent k m:ℂ)*rayLog θ z) *
      (collisionUnit k P ξ z * binomialRoot k (b/z)) * z⁻¹)

theorem outerRate_pow (hk : 0 < k) (hn : m+n=k+1) (hp : P.eval ξ ≠ 0)
    (h : Q = (X-C ξ)^m * P) (hd : phase θ ^ n = unitDirection (P.eval ξ))
    (b : ℂ) (hz : z ≠ 0) :
    outerRate k m P ξ θ b z ^ k = (z-b)/Q.eval (ξ+z) := by
  rw [outerRate,mul_pow,branchScale_pow hk hp hn hd,mul_pow,mul_pow,
    collision_exponential_pow hk hn (exp_rayLog θ hz),mul_pow,collisionUnit_pow hk,
    binomialRoot,Complex.cpow_nat_inv_pow _ hk.ne',inv_pow,h,eval_mul,eval_pow,eval_sub,
    eval_X,eval_C,add_sub_cancel_left]
  by_cases he : P.eval (ξ+z) = 0
  · simp [he]
  field_simp
  rw [mul_comm _ (z^m),← mul_assoc,← pow_add,hn,pow_succ]
  ring

theorem annularPoint_rayLog (b : ℂ) (θ : ℝ) (hz : z ≠ 0) :
    annularPoint b (rayLog θ z) = (z,b/z) := by
  rw [annularPoint,Complex.exp_neg,exp_rayLog θ hz,div_eq_mul_inv]

def OuterDomain (θ ρ r : ℝ) (q : ℂ × ℂ) : Prop :=
  q.2 / phase θ ∈ Complex.slitPlane ∧ ‖q.2‖ < ρ ∧ ‖q.1/q.2‖ < r⁻¹

theorem OuterDomain.ne_zero (h : OuterDomain θ ρ r (b,z)) : z ≠ 0 :=
  fun hz => Complex.slitPlane_ne_zero h.1 (by simp [hz])

theorem OuterDomain.open_nhds (h : OuterDomain θ ρ r (b,z)) :
    ∀ᶠ q in 𝓝 (b,z), OuterDomain θ ρ r q := by
  have hv := continuous_snd.tendsto (b,z)
  exact ((hv.div_const (phase θ)).eventually (Complex.isOpen_slitPlane.mem_nhds h.1)).and
    ((hv.norm.eventually (gt_mem_nhds h.2.1)).and
      (((continuous_fst.tendsto (b,z)).div hv h.ne_zero).norm.eventually (gt_mem_nhds h.2.2)))

theorem outerCoordinate_regular
    (hd : AnnularDomain k m (collisionUnit k P ξ) V R ρ r)
    (ho : OuterDomain θ ρ r (b,z)) :
    AnalyticAt ℂ (outerCoordinate k m P ξ θ V R) (b,z) ∧
      fiberRate (outerCoordinate k m P ξ θ V R) (b,z) = outerRate k m P ξ θ b z := by
  have hn := ho.ne_zero
  have h := hd z (b/z) ho.2.1 ho.2.2
  rw [← annularPoint_rayLog b θ hn] at h
  obtain ⟨hV,hR,h⟩ := h
  obtain ⟨hl,hl'⟩ := rayLog_regular ho.1
  constructor
  · have h₁ := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (b,z)
    have h₂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (b,z)
    have hL : AnalyticAt ℂ (fun q : ℂ × ℂ => rayLog θ q.2) (b,z) := hl.comp h₂
    let T := fun q : ℂ × ℂ => annularPoint q.1 (rayLog θ q.2)
    have ht : AnalyticAt ℂ T (b,z) := hL.cexp'.prod (h₁.mul hL.neg.cexp')
    exact analyticAt_const.mul ((analyticAt_const.mul hL).cexp'.mul
      ((hV.comp (f := T) ht).add (hL.mul (hR.comp (f := T) ht))))
  · have hv := (((annularValue_deriv h).comp z hl').const_mul
      (branchScale k m P ξ θ)).deriv
    rw [annularPoint_rayLog b θ hn] at hv
    exact hv

end HeunSpectralTrees.Geometry
