module

public import HeunSpectralTrees.Geometry.Branch
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rescaled displacement and velocity at departure -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t a : ℂ} {γ : ℝ → ℂ}

def scaledPosition (k : ℕ) (t : ℂ) (γ : ℝ → ℂ) (s : ℝ) : ℂ :=
  (γ s-t)/(departureScale k s:ℂ)

def scaledVelocity (k : ℕ) (γ : ℝ → ℂ) (s : ℝ) : ℂ :=
  deriv γ s * (s:ℂ)/(departureScale k s:ℂ)

theorem IsShortestRay.scaled_equation (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) {s : ℝ} (hs : 0 < s) :
    scaledPosition k t γ s * scaledVelocity k γ s ^ k = Q.eval (γ s) := by
  rw [scaledPosition,scaledVelocity,div_pow,div_mul_div_comm,mul_pow,
    ← pow_succ',departureScale_pow k hs,← mul_assoc,hγ.arclength hk hd hQ hm hs,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))]

theorem IsShortestRay.scaled_velocity_limit (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (h : Tendsto (scaledPosition k t γ) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (scaledVelocity k γ) (𝓝[>] 0) (𝓝 (a/(coneExponent k:ℂ))) := by
  have hc := Complex.ofReal_ne_zero.mpr (coneExponent_pos k).ne'
  apply (h.div (hγ.ratio_limit hk hd hQ hm hq) hc).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hx := sub_ne_zero.mpr (hγ.regular hk hd hm hs).1
  have hv := hγ.velocity_ne_zero hk hd hQ hm hs
  change scaledPosition k t γ s / (departureRatio t γ s / (s:ℂ)) = scaledVelocity k γ s
  rw [scaledPosition,scaledVelocity,departureRatio]
  field_simp

theorem departureScale_zero (hk : 0 < k) :
    Tendsto (fun s => (departureScale k s:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (departureScale k) :=
    continuous_id.rpow_const fun _ => Or.inr (by positivity)
  have h := (Complex.continuous_ofReal.comp hc).continuousAt.continuousWithinAt
    (x := 0) (s := Ioi 0)
  simpa only [ContinuousWithinAt,Function.comp_def,departureScale,
    Real.zero_rpow (by positivity : (k:ℝ)/(k+1:ℝ) ≠ 0),Complex.ofReal_zero] using h

/-- A continuous two-point divided difference that also works on
the diagonal. Its actual diagonal value is unnecessary here. -/
theorem continuous_polynomial_slope (Q : Polynomial ℂ) :
    ∃ S : ℂ × ℂ → ℂ, Continuous S ∧
      ∀ x y : ℂ, Q.eval x - Q.eval y = (x-y) * S (x,y) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨A,hA,he⟩ := hP
    obtain ⟨B,hB,he'⟩ := hQ
    refine ⟨fun u => A u + B u,hA.add hB,fun x y => ?_⟩
    rw [eval_add,eval_add,mul_add,← he,← he']
    ring
  | monomial n a =>
    refine ⟨fun u => a * ∑ i ∈ Finset.range n, u.1 ^ i * u.2 ^ (n-1-i),
      by fun_prop,fun x y => ?_⟩
    rw [eval_monomial,eval_monomial,← mul_sub,← (Commute.all x y).mul_geom_sum₂]
    ring

def velocitySlope (k : ℕ) (v w : ℂ) : ℂ :=
  ∑ i ∈ Finset.range k, v ^ i * w ^ (k-1-i)

theorem velocitySlope_self (k : ℕ) (v : ℂ) :
    velocitySlope k v v = (k:ℂ) * v ^ (k-1) := by
  unfold velocitySlope
  rw [Finset.sum_congr (s₂ := Finset.range k) (g := fun _ => v ^ (k-1)) rfl
    (by intro i hi; rw [← pow_add,Nat.add_sub_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))])]
  simp

end HeunSpectralTrees.Geometry
